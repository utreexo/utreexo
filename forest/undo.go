package forest

import (
	"encoding/binary"
	"fmt"
	"hash/crc32"
	"io"
	"os"
	"path/filepath"
	"sort"

	"github.com/utreexo/utreexo"
)

const (
	// undoSegRollSize triggers rolling to a new undo_seg_XXXXXX.dat file (~256 MiB).
	undoSegRollSize int64 = 256 << 20

	undoSegOffsetBits = 40
	undoSegOffsetMask = (uint64(1) << undoSegOffsetBits) - 1
)

// packUndoIdx encodes (segID, segOffset) into an 8-byte undo_idx.dat entry:
// [segID: 24 bits | segOffset: 40 bits].
func packUndoIdx(segID uint32, segOffset uint64) uint64 {
	return (uint64(segID) << undoSegOffsetBits) | (segOffset & undoSegOffsetMask)
}

func unpackUndoIdx(entry uint64) (segID uint32, segOffset uint64) {
	return uint32(entry >> undoSegOffsetBits), entry & undoSegOffsetMask
}

// delOrderChecksum computes a fast 2-byte order-sensitive CRC32C checksum over delHashes.
func delOrderChecksum(delHashes []utreexo.Hash) uint16 {
	if len(delHashes) == 0 {
		return 0
	}
	var crc uint32
	for i := range delHashes {
		crc = crc32.Update(crc, crc32cTable, delHashes[i][:])
	}
	return uint16(crc)
}

// undoRecord represents the decoded undo metadata for one block.
type undoRecord struct {
	numAdds     uint32
	numDels     uint32
	delChecksum uint16
	delDeltas   []uint64 // numLeavesBefore - leafPos[i] in caller delHashes order
}

// encodeUndoRecord encodes a single block's undo payload:
// [numAdds: 4B | numDels: 4B | delChecksum: 2B | uvarint(numLeavesBefore - leafPos[i])...]
//
// addIndex is NOT stored; it is derived in O(log B) from blockPrefix during Undo.
func encodeUndoRecord(numAdds uint32, numLeavesBefore uint64, delPositions []uint64, delHashes []utreexo.Hash) []byte {
	checksum := delOrderChecksum(delHashes)
	// Header 10 bytes + average ~4.1 bytes/del (allocate 5 bytes/del headroom).
	buf := make([]byte, 10, 10+len(delPositions)*5)
	binary.LittleEndian.PutUint32(buf[0:4], numAdds)
	binary.LittleEndian.PutUint32(buf[4:8], uint32(len(delPositions)))
	binary.LittleEndian.PutUint16(buf[8:10], checksum)

	var vbuf [binary.MaxVarintLen64]byte
	for _, lp := range delPositions {
		delta := numLeavesBefore - lp
		n := binary.PutUvarint(vbuf[:], delta)
		buf = append(buf, vbuf[:n]...)
	}
	return buf
}

func decodeUndoRecord(data []byte) (undoRecord, error) {
	if len(data) < 10 {
		return undoRecord{}, fmt.Errorf("undo record truncated: len=%d", len(data))
	}
	rec := undoRecord{
		numAdds:     binary.LittleEndian.Uint32(data[0:4]),
		numDels:     binary.LittleEndian.Uint32(data[4:8]),
		delChecksum: binary.LittleEndian.Uint16(data[8:10]),
	}
	if rec.numDels == 0 {
		return rec, nil
	}
	rec.delDeltas = make([]uint64, rec.numDels)
	off := 10
	for i := uint32(0); i < rec.numDels; i++ {
		delta, n := binary.Uvarint(data[off:])
		if n <= 0 {
			return undoRecord{}, fmt.Errorf("corrupt varint in undo record at del %d", i)
		}
		rec.delDeltas[i] = delta
		off += n
	}
	return rec, nil
}

// undoLog manages full-history (or depth-bounded) per-block undo records across
// an uncommitted in-memory buffer and optional segmented on-disk files
// (undo_seg_XXXXXX.dat + undo_idx.dat).
//
// Blocks are indexed 0 .. totalBlocks-1:
//   - Blocks [0 .. committedBase-1] have been pruned (only when undoDepth > 0).
//   - Blocks [committedBase .. committedLive-1] live on disk (located via undoIdx).
//   - Blocks [committedLive .. totalBlocks-1] live in RAM in pending.
//
// Reorg safety:
//   - committedOnDisk is the block count committed by the last superblock.
//   - If Undo pops committed blocks before the next Flush, committedLive drops
//     below committedOnDisk, signaling Flush() to route replacement undo bytes
//     through checkpoint.wal (optionalReorgUndoPayload) rather than overwriting
//     prevGen's committed undo_seg_*.dat bytes in Step 1.
type undoLog struct {
	dbpath    string // empty in NewMemory mode
	undoDepth uint64 // 0 = retain full history to genesis

	// Committed on-disk state (populated when dbpath != "").
	committedOnDisk uint64   // totalBlocks committed in latest superblock
	committedLive   uint64   // number of committed blocks still live (<= committedOnDisk)
	prunedBefore    uint64   // blocks < prunedBefore have been unlinked by undoDepth
	activeSegID     uint32   // active undo_seg_XXXXXX.dat id at committedOnDisk
	activeSegEnd    uint64   // committed byte length of activeSegID
	undoIdx         []uint64 // in-RAM mirror of undo_idx.dat (8B/block, 7.5 MB @ 943k blocks)

	// Uncommitted encoded records appended after committedLive.
	pending      [][]byte
	pendingBytes int64

	// Cached open read-only handles for older undo segments, plus active writer.
	segFiles map[uint32]*os.File
}

func newUndoLog(dbpath string, undoDepth uint64) *undoLog {
	return &undoLog{
		dbpath:    dbpath,
		undoDepth: undoDepth,
		segFiles:  make(map[uint32]*os.File),
	}
}

func undoSegPath(dbpath string, segID uint32) string {
	return filepath.Join(dbpath, fmt.Sprintf("undo_seg_%06d.dat", segID))
}

// reorgedCommitted reports whether Undo has shrunk below the last committed superblock.
func (u *undoLog) reorgedCommitted() bool {
	return u.committedLive < u.committedOnDisk
}

// appendBlock encodes and buffers one block's undo record in RAM.
func (u *undoLog) appendBlock(numAdds uint32, numLeavesBefore uint64, delPositions []uint64, delHashes []utreexo.Hash) {
	rec := encodeUndoRecord(numAdds, numLeavesBefore, delPositions, delHashes)
	u.pending = append(u.pending, rec)
	u.pendingBytes += int64(len(rec) + 16)

	// In pure in-memory mode with a configured undoDepth, drop expired old records.
	if u.dbpath == "" && u.undoDepth > 0 {
		for uint64(len(u.pending)) > u.undoDepth {
			u.pendingBytes -= int64(len(u.pending[0]) + 16)
			u.pending[0] = nil
			u.pending = u.pending[1:]
			u.prunedBefore++
			u.committedLive++ // keeps committedLive + len(pending) == total blocks
		}
	}
}

// peekLast reads and decodes the most recent block's undo record without removing it.
func (u *undoLog) peekLast() (undoRecord, error) {
	if len(u.pending) > 0 {
		return decodeUndoRecord(u.pending[len(u.pending)-1])
	}
	if u.committedLive <= u.prunedBefore {
		if u.committedLive == 0 {
			return undoRecord{}, fmt.Errorf("no blocks to undo")
		}
		return undoRecord{}, fmt.Errorf("undo history pruned below block %d (UndoDepth=%d)",
			u.prunedBefore, u.undoDepth)
	}
	blockIdx := u.committedLive - 1
	return u.readCommittedBlock(blockIdx)
}

// popLast removes the most recent block's undo record (called only after Undo succeeds).
func (u *undoLog) popLast() {
	if len(u.pending) > 0 {
		last := len(u.pending) - 1
		u.pendingBytes -= int64(len(u.pending[last]) + 16)
		u.pending[last] = nil
		u.pending = u.pending[:last]
		return
	}
	if u.committedLive > u.prunedBefore {
		u.committedLive--
	}
}

func (u *undoLog) resetPending() {
	clear(u.pending)
	u.pending = u.pending[:0]
	u.pendingBytes = 0
}

func (u *undoLog) getSegFile(segID uint32) (*os.File, error) {
	if f, ok := u.segFiles[segID]; ok {
		return f, nil
	}
	f, err := os.OpenFile(undoSegPath(u.dbpath, segID), os.O_RDWR|os.O_CREATE, 0o600)
	if err != nil {
		return nil, err
	}
	u.segFiles[segID] = f
	return f, nil
}

func (u *undoLog) readCommittedBlock(blockIdx uint64) (undoRecord, error) {
	if blockIdx >= uint64(len(u.undoIdx)) {
		return undoRecord{}, fmt.Errorf("undo index out of range: block %d >= %d", blockIdx, len(u.undoIdx))
	}
	entry := u.undoIdx[blockIdx]
	if entry == ^uint64(0) {
		return undoRecord{}, fmt.Errorf("undo record for block %d has been pruned", blockIdx)
	}
	segID, segOff := unpackUndoIdx(entry)
	f, err := u.getSegFile(segID)
	if err != nil {
		return undoRecord{}, fmt.Errorf("open undo segment %d: %w", segID, err)
	}

	var lenBuf [4]byte
	if _, err := f.ReadAt(lenBuf[:], int64(segOff)); err != nil {
		return undoRecord{}, fmt.Errorf("read undo len seg=%d off=%d: %w", segID, segOff, err)
	}
	recLen := binary.LittleEndian.Uint32(lenBuf[:])
	payload := make([]byte, recLen)
	if _, err := f.ReadAt(payload, int64(segOff)+4); err != nil {
		return undoRecord{}, fmt.Errorf("read undo payload seg=%d off=%d len=%d: %w", segID, segOff, recLen, err)
	}
	return decodeUndoRecord(payload)
}

func (u *undoLog) closeFiles() error {
	var firstErr error
	for id, f := range u.segFiles {
		if err := f.Close(); err != nil && firstErr == nil {
			firstErr = err
		}
		delete(u.segFiles, id)
	}
	return firstErr
}

// deriveAddIndex computes the creation-block addIndex of leafPos using binary search
// on the cumulative blockPrefix slice (len == numBlocks + 1, blockPrefix[0] == 0).
func deriveAddIndex(blockPrefix []uint64, leafPos uint64) (int32, error) {
	numBlocks := len(blockPrefix) - 1
	if numBlocks <= 0 || leafPos >= blockPrefix[numBlocks] {
		return 0, fmt.Errorf("leafPos %d out of range for numLeaves %d", leafPos, blockPrefix[numBlocks])
	}
	// Smallest block index b such that blockPrefix[b+1] > leafPos.
	b := sort.Search(numBlocks, func(i int) bool {
		return blockPrefix[i+1] > leafPos
	})
	if b >= numBlocks || leafPos < blockPrefix[b] {
		return 0, fmt.Errorf("internal error deriving addIndex for leafPos %d", leafPos)
	}
	idx := leafPos - blockPrefix[b]
	if idx > maxAddIndex {
		return 0, fmt.Errorf("derived addIndex %d exceeds max %d", idx, maxAddIndex)
	}
	return int32(idx), nil
}

// readBlockCountsFile loads block_counts.dat (4 bytes uint32 per block) into blockPrefix.
func readBlockCountsFile(r io.ReaderAt, size int64) ([]uint64, error) {
	if size == 0 {
		return []uint64{0}, nil
	}
	if size%4 != 0 {
		return nil, fmt.Errorf("block_counts.dat size %d is not a multiple of 4", size)
	}
	n := int(size / 4)
	buf := make([]byte, size)
	if _, err := r.ReadAt(buf, 0); err != nil && err != io.EOF {
		return nil, err
	}
	prefix := make([]uint64, n+1)
	var sum uint64
	for i := 0; i < n; i++ {
		sum += uint64(binary.LittleEndian.Uint32(buf[i*4:]))
		prefix[i+1] = sum
	}
	return prefix, nil
}
