package forest

import (
	"bufio"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"math/bits"
	"os"
	"path/filepath"
	"slices"
	"sync/atomic"

	"github.com/utreexo/utreexo"
)

const (
	metaMagic   uint32 = 0x55584652 // "UXFR"
	metaVersion uint32 = 1
	metaSlotSz  int64  = 4096

	walMagic   uint32 = 0x5558574C // "UXWL"
	walVersion uint32 = 1

	topTreeMagic   uint32 = 0x55585454 // "UXTT"
	topTreeVersion uint32 = 1

	metaFileName        = "meta.dat"
	walFileName         = "checkpoint.wal"
	tileDirFileName     = "tile_dir.dat"
	row8RootsFileName   = "row8_roots.dat"
	topTreeFileName     = "top_tree.dat"
	blockCountsFileName = "block_counts.dat"
	undoIdxFileName     = "undo_idx.dat"
	posIndexFileName    = "posindex.dat"

	// Coalesce disk write gaps smaller than 64 KiB during Step-3 Flush delta apply.
	writeCoalesceMaxGap = 64 << 10
)

type superblock struct {
	gen              uint64
	bestHash         [32]byte
	numLeaves        uint64
	numBlocks        uint64
	hotSegID         uint32
	hotSegEnd        uint64
	coldSegID        uint32
	coldSegEnd       uint64
	undoSegID        uint32
	undoSegEnd       uint64
	undoPrunedBefore uint64
	tileDirLen       uint64
	row8Len          uint64
}

func encodeSuperblock(sb superblock) [metaSlotSz]byte {
	var buf [metaSlotSz]byte
	binary.LittleEndian.PutUint32(buf[0:4], metaMagic)
	binary.LittleEndian.PutUint32(buf[4:8], metaVersion)
	binary.LittleEndian.PutUint64(buf[8:16], sb.gen)
	copy(buf[16:48], sb.bestHash[:])
	binary.LittleEndian.PutUint64(buf[48:56], sb.numLeaves)
	binary.LittleEndian.PutUint64(buf[56:64], sb.numBlocks)
	binary.LittleEndian.PutUint32(buf[64:68], sb.hotSegID)
	binary.LittleEndian.PutUint64(buf[68:76], sb.hotSegEnd)
	binary.LittleEndian.PutUint32(buf[76:80], sb.coldSegID)
	binary.LittleEndian.PutUint64(buf[80:88], sb.coldSegEnd)
	binary.LittleEndian.PutUint32(buf[88:92], sb.undoSegID)
	binary.LittleEndian.PutUint64(buf[92:100], sb.undoSegEnd)
	binary.LittleEndian.PutUint64(buf[100:108], sb.undoPrunedBefore)
	binary.LittleEndian.PutUint64(buf[108:116], sb.tileDirLen)
	binary.LittleEndian.PutUint64(buf[116:124], sb.row8Len)
	crc := crc32.Checksum(buf[0:124], crc32cTable)
	binary.LittleEndian.PutUint32(buf[124:128], crc)
	return buf
}

func decodeSuperblock(buf []byte) (superblock, bool) {
	if len(buf) < 128 {
		return superblock{}, false
	}
	if binary.LittleEndian.Uint32(buf[0:4]) != metaMagic ||
		binary.LittleEndian.Uint32(buf[4:8]) != metaVersion {
		return superblock{}, false
	}
	wantCRC := binary.LittleEndian.Uint32(buf[124:128])
	if crc32.Checksum(buf[0:124], crc32cTable) != wantCRC {
		return superblock{}, false
	}
	var sb superblock
	sb.gen = binary.LittleEndian.Uint64(buf[8:16])
	copy(sb.bestHash[:], buf[16:48])
	sb.numLeaves = binary.LittleEndian.Uint64(buf[48:56])
	sb.numBlocks = binary.LittleEndian.Uint64(buf[56:64])
	sb.hotSegID = binary.LittleEndian.Uint32(buf[64:68])
	sb.hotSegEnd = binary.LittleEndian.Uint64(buf[68:76])
	sb.coldSegID = binary.LittleEndian.Uint32(buf[76:80])
	sb.coldSegEnd = binary.LittleEndian.Uint64(buf[80:88])
	sb.undoSegID = binary.LittleEndian.Uint32(buf[88:92])
	sb.undoSegEnd = binary.LittleEndian.Uint64(buf[92:100])
	sb.undoPrunedBefore = binary.LittleEndian.Uint64(buf[100:108])
	sb.tileDirLen = binary.LittleEndian.Uint64(buf[108:116])
	sb.row8Len = binary.LittleEndian.Uint64(buf[116:124])
	return sb, true
}

func readLatestSuperblock(dbpath string) (superblock, bool, error) {
	p := filepath.Join(dbpath, metaFileName)
	data, err := os.ReadFile(p)
	if err != nil {
		if os.IsNotExist(err) {
			return superblock{}, false, nil
		}
		return superblock{}, false, err
	}
	var best superblock
	found := false
	for slot := int64(0); slot < 2; slot++ {
		off := slot * metaSlotSz
		if int64(len(data)) < off+128 {
			continue
		}
		sb, ok := decodeSuperblock(data[off : off+128])
		if !ok {
			continue
		}
		if !found || sb.gen > best.gen {
			best = sb
			found = true
		}
	}
	if !found {
		return superblock{}, false, fmt.Errorf("corrupt %s: no valid superblock slot found", metaFileName)
	}
	return best, true, nil
}

func writeSuperblock(dbpath string, sb superblock) error {
	p := filepath.Join(dbpath, metaFileName)
	var created bool
	if _, err := os.Stat(p); os.IsNotExist(err) {
		created = true
	}
	f, err := os.OpenFile(p, os.O_CREATE|os.O_RDWR, 0o600)
	if err != nil {
		return err
	}
	buf := encodeSuperblock(sb)
	slot := int64(sb.gen % 2)
	if _, err := f.WriteAt(buf[:], slot*metaSlotSz); err != nil {
		_ = f.Close()
		return err
	}
	if err := f.Sync(); err != nil {
		_ = f.Close()
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	if created {
		return syncDir(dbpath)
	}
	return nil
}

// --- Top-Tree + Partial Tail Tile serialization (top_tree.dat) ---

func encodeTopAndTail(top *topTree, tail *subtree256) []byte {
	var tailBuf [tileLeaves]utreexo.Hash
	tailMask, tailHashes := tail.exportCompact(tailBuf[:0])

	numChunks := top.numChunks
	neWords := (numChunks + 63) >> 6
	totalLen := 4 + 4 + 8 + int(numChunks)*32 + int(neWords)*8 + 32 + 4 + len(tailHashes)*32 + 4
	out := make([]byte, 0, totalLen)

	var hdr [16]byte
	binary.LittleEndian.PutUint32(hdr[0:4], topTreeMagic)
	binary.LittleEndian.PutUint32(hdr[4:8], topTreeVersion)
	binary.LittleEndian.PutUint64(hdr[8:16], numChunks)
	out = append(out, hdr[:]...)

	for i := uint64(0); i < numChunks; i++ {
		out = append(out, top.levels[0][i][:]...)
	}
	var wbuf [8]byte
	for i := uint64(0); i < neWords; i++ {
		var w uint64
		if i < uint64(len(top.nonEmpty[0])) {
			w = top.nonEmpty[0][i]
		}
		binary.LittleEndian.PutUint64(wbuf[:], w)
		out = append(out, wbuf[:]...)
	}

	// Partial tail tile: mask(32B) + count(4B) + liveHashes(count*32B).
	for w := 0; w < 4; w++ {
		binary.LittleEndian.PutUint64(wbuf[:], tailMask[w])
		out = append(out, wbuf[:]...)
	}
	var cbuf [4]byte
	binary.LittleEndian.PutUint32(cbuf[:], uint32(len(tailHashes)))
	out = append(out, cbuf[:]...)
	for i := range tailHashes {
		out = append(out, tailHashes[i][:]...)
	}

	crc := crc32.Checksum(out, crc32cTable)
	binary.LittleEndian.PutUint32(cbuf[:], crc)
	out = append(out, cbuf[:]...)
	return out
}

func decodeTopAndTail(data []byte, top *topTree, tail *subtree256) error {
	if len(data) < 16+32+4+4 {
		return fmt.Errorf("top_tree.dat too short: %d", len(data))
	}
	wantCRC := binary.LittleEndian.Uint32(data[len(data)-4:])
	if crc32.Checksum(data[:len(data)-4], crc32cTable) != wantCRC {
		return fmt.Errorf("top_tree.dat CRC32C mismatch")
	}
	if binary.LittleEndian.Uint32(data[0:4]) != topTreeMagic ||
		binary.LittleEndian.Uint32(data[4:8]) != topTreeVersion {
		return fmt.Errorf("top_tree.dat magic/version mismatch")
	}
	numChunks := binary.LittleEndian.Uint64(data[8:16])
	neWords := (numChunks + 63) >> 6

	off := 16
	level0Bytes := int(numChunks) * 32
	neBytes := int(neWords) * 8
	if off+level0Bytes+neBytes+36 > len(data)-4 {
		return fmt.Errorf("top_tree.dat truncated for %d chunks", numChunks)
	}

	top.ensureLevelLen(0, numChunks)
	top.levels[0] = top.levels[0][:numChunks]
	top.nonEmpty[0] = top.nonEmpty[0][:neWords]
	for i := uint64(0); i < numChunks; i++ {
		copy(top.levels[0][i][:], data[off:off+32])
		off += 32
	}
	for i := uint64(0); i < neWords; i++ {
		top.nonEmpty[0][i] = binary.LittleEndian.Uint64(data[off : off+8])
		off += 8
	}
	top.rebuildFromLevel0(numChunks)

	var tailMask mask256
	for w := 0; w < 4; w++ {
		tailMask[w] = binary.LittleEndian.Uint64(data[off : off+8])
		off += 8
	}
	tailCount := binary.LittleEndian.Uint32(data[off : off+4])
	off += 4
	if tailCount > tileLeaves || off+int(tailCount)*32 != len(data)-4 {
		return fmt.Errorf("top_tree.dat tail tile length mismatch")
	}
	var tailHashes [tileLeaves]utreexo.Hash
	for i := uint32(0); i < tailCount; i++ {
		copy(tailHashes[i][:], data[off:off+32])
		off += 32
	}
	tail.loadCompact(tailMask, tailHashes[:tailCount])
	return nil
}

// --- Checkpoint WAL (checkpoint.wal) ---

type tileDirDelta struct {
	tileID uint64
	entry  uint64
}

type row8Delta struct {
	tileID uint64
	root   utreexo.Hash
}

type reorgUndoChunk struct {
	segID  uint32
	segOff uint64
	data   []byte
}

type checkpointWAL struct {
	sb superblock

	tileDirDeltas []tileDirDelta
	row8Deltas    []row8Delta
	topAndTail    []byte

	blockCountsFrom  uint64
	blockCountsDelta []uint32

	undoIdxFrom  uint64
	undoIdxDelta []uint64

	reorgUndoChunks []reorgUndoChunk
	deadSegments    []segKey
}

func writeCheckpointWAL(dbpath string, w *checkpointWAL, partialCorrupt bool) error {
	p := filepath.Join(dbpath, walFileName)
	var created bool
	if _, err := os.Stat(p); os.IsNotExist(err) {
		created = true
	}
	f, err := os.OpenFile(p, os.O_CREATE|os.O_RDWR|os.O_TRUNC, 0o600)
	if err != nil {
		return err
	}

	bw := bufio.NewWriterSize(f, 1<<20)
	hasher := crc32.New(crc32cTable)
	mw := io.MultiWriter(bw, hasher)

	var hdr [140]byte
	binary.LittleEndian.PutUint32(hdr[0:4], walMagic)
	binary.LittleEndian.PutUint32(hdr[4:8], walVersion)
	sbBytes := encodeSuperblock(w.sb)
	copy(hdr[8:136], sbBytes[:128])
	if _, err := mw.Write(hdr[:136]); err != nil {
		_ = f.Close()
		return err
	}

	var u64 [8]byte
	var u32 [4]byte

	writeU64 := func(v uint64) error {
		binary.LittleEndian.PutUint64(u64[:], v)
		_, err := mw.Write(u64[:])
		return err
	}
	writeU32 := func(v uint32) error {
		binary.LittleEndian.PutUint32(u32[:], v)
		_, err := mw.Write(u32[:])
		return err
	}

	// 1. tileDirDeltas
	if err := writeU64(uint64(len(w.tileDirDeltas))); err != nil {
		_ = f.Close()
		return err
	}
	var tdBuf [16]byte
	for _, d := range w.tileDirDeltas {
		binary.LittleEndian.PutUint64(tdBuf[0:8], d.tileID)
		binary.LittleEndian.PutUint64(tdBuf[8:16], d.entry)
		if _, err := mw.Write(tdBuf[:]); err != nil {
			_ = f.Close()
			return err
		}
	}

	// 2. row8Deltas
	if err := writeU64(uint64(len(w.row8Deltas))); err != nil {
		_ = f.Close()
		return err
	}
	var r8Buf [40]byte
	for _, d := range w.row8Deltas {
		binary.LittleEndian.PutUint64(r8Buf[0:8], d.tileID)
		copy(r8Buf[8:40], d.root[:])
		if _, err := mw.Write(r8Buf[:]); err != nil {
			_ = f.Close()
			return err
		}
	}

	// 3. topAndTail
	if err := writeU64(uint64(len(w.topAndTail))); err != nil {
		_ = f.Close()
		return err
	}
	if _, err := mw.Write(w.topAndTail); err != nil {
		_ = f.Close()
		return err
	}

	// 4. blockCountsDelta
	if err := writeU64(w.blockCountsFrom); err != nil {
		_ = f.Close()
		return err
	}
	if err := writeU64(uint64(len(w.blockCountsDelta))); err != nil {
		_ = f.Close()
		return err
	}
	for _, c := range w.blockCountsDelta {
		if err := writeU32(c); err != nil {
			_ = f.Close()
			return err
		}
	}

	// 5. undoIdxDelta
	if err := writeU64(w.undoIdxFrom); err != nil {
		_ = f.Close()
		return err
	}
	if err := writeU64(uint64(len(w.undoIdxDelta))); err != nil {
		_ = f.Close()
		return err
	}
	for _, e := range w.undoIdxDelta {
		if err := writeU64(e); err != nil {
			_ = f.Close()
			return err
		}
	}

	// 6. reorgUndoChunks
	if err := writeU64(uint64(len(w.reorgUndoChunks))); err != nil {
		_ = f.Close()
		return err
	}
	for _, ch := range w.reorgUndoChunks {
		if err := writeU32(ch.segID); err != nil {
			_ = f.Close()
			return err
		}
		if err := writeU64(ch.segOff); err != nil {
			_ = f.Close()
			return err
		}
		if err := writeU64(uint64(len(ch.data))); err != nil {
			_ = f.Close()
			return err
		}
		if _, err := mw.Write(ch.data); err != nil {
			_ = f.Close()
			return err
		}
	}

	// 7. deadSegments
	if err := writeU64(uint64(len(w.deadSegments))); err != nil {
		_ = f.Close()
		return err
	}
	var dsBuf [5]byte
	for _, k := range w.deadSegments {
		if k.isCold {
			dsBuf[0] = 1
		} else {
			dsBuf[0] = 0
		}
		binary.LittleEndian.PutUint32(dsBuf[1:5], k.segID)
		if _, err := mw.Write(dsBuf[:]); err != nil {
			_ = f.Close()
			return err
		}
	}

	crc := hasher.Sum32()
	if partialCorrupt {
		// Simulate torn WAL write for deterministic crash tests.
		crc ^= 0xDEADBEEF
	}
	binary.LittleEndian.PutUint32(u32[:], crc)
	if _, err := bw.Write(u32[:]); err != nil {
		_ = f.Close()
		return err
	}
	if err := bw.Flush(); err != nil {
		_ = f.Close()
		return err
	}
	if err := f.Sync(); err != nil {
		_ = f.Close()
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	if created {
		return syncDir(dbpath)
	}
	return nil
}

func readCheckpointWAL(dbpath string) (*checkpointWAL, bool, error) {
	p := filepath.Join(dbpath, walFileName)
	data, err := os.ReadFile(p)
	if err != nil {
		if os.IsNotExist(err) {
			return nil, false, nil
		}
		return nil, false, err
	}
	if len(data) < 136+4 {
		return nil, false, nil
	}
	wantCRC := binary.LittleEndian.Uint32(data[len(data)-4:])
	if crc32.Checksum(data[:len(data)-4], crc32cTable) != wantCRC {
		return nil, false, nil
	}
	if binary.LittleEndian.Uint32(data[0:4]) != walMagic ||
		binary.LittleEndian.Uint32(data[4:8]) != walVersion {
		return nil, false, nil
	}
	sb, ok := decodeSuperblock(data[8:136])
	if !ok {
		return nil, false, nil
	}

	body := data[:len(data)-4]
	off := 136
	readU64 := func() (uint64, bool) {
		if off+8 > len(body) {
			return 0, false
		}
		v := binary.LittleEndian.Uint64(body[off : off+8])
		off += 8
		return v, true
	}
	readU32 := func() (uint32, bool) {
		if off+4 > len(body) {
			return 0, false
		}
		v := binary.LittleEndian.Uint32(body[off : off+4])
		off += 4
		return v, true
	}

	w := &checkpointWAL{sb: sb}

	// 1. tileDirDeltas
	nTD, ok := readU64()
	if !ok || off+int(nTD)*16 > len(body) {
		return nil, false, nil
	}
	if nTD > 0 {
		w.tileDirDeltas = make([]tileDirDelta, nTD)
		for i := uint64(0); i < nTD; i++ {
			w.tileDirDeltas[i] = tileDirDelta{
				tileID: binary.LittleEndian.Uint64(body[off : off+8]),
				entry:  binary.LittleEndian.Uint64(body[off+8 : off+16]),
			}
			off += 16
		}
	}

	// 2. row8Deltas
	nR8, ok := readU64()
	if !ok || off+int(nR8)*40 > len(body) {
		return nil, false, nil
	}
	if nR8 > 0 {
		w.row8Deltas = make([]row8Delta, nR8)
		for i := uint64(0); i < nR8; i++ {
			w.row8Deltas[i].tileID = binary.LittleEndian.Uint64(body[off : off+8])
			copy(w.row8Deltas[i].root[:], body[off+8:off+40])
			off += 40
		}
	}

	// 3. topAndTail
	nTT, ok := readU64()
	if !ok || off+int(nTT) > len(body) {
		return nil, false, nil
	}
	w.topAndTail = append([]byte(nil), body[off:off+int(nTT)]...)
	off += int(nTT)

	// 4. blockCountsDelta
	bcFrom, ok := readU64()
	if !ok {
		return nil, false, nil
	}
	w.blockCountsFrom = bcFrom
	nBC, ok := readU64()
	if !ok || off+int(nBC)*4 > len(body) {
		return nil, false, nil
	}
	if nBC > 0 {
		w.blockCountsDelta = make([]uint32, nBC)
		for i := uint64(0); i < nBC; i++ {
			w.blockCountsDelta[i] = binary.LittleEndian.Uint32(body[off : off+4])
			off += 4
		}
	}

	// 5. undoIdxDelta
	uiFrom, ok := readU64()
	if !ok {
		return nil, false, nil
	}
	w.undoIdxFrom = uiFrom
	nUI, ok := readU64()
	if !ok || off+int(nUI)*8 > len(body) {
		return nil, false, nil
	}
	if nUI > 0 {
		w.undoIdxDelta = make([]uint64, nUI)
		for i := uint64(0); i < nUI; i++ {
			w.undoIdxDelta[i] = binary.LittleEndian.Uint64(body[off : off+8])
			off += 8
		}
	}

	// 6. reorgUndoChunks
	nRC, ok := readU64()
	if !ok {
		return nil, false, nil
	}
	if nRC > 0 {
		w.reorgUndoChunks = make([]reorgUndoChunk, nRC)
		for i := uint64(0); i < nRC; i++ {
			segID, ok := readU32()
			if !ok {
				return nil, false, nil
			}
			segOff, ok := readU64()
			if !ok {
				return nil, false, nil
			}
			dlen, ok := readU64()
			if !ok || off+int(dlen) > len(body) {
				return nil, false, nil
			}
			w.reorgUndoChunks[i] = reorgUndoChunk{
				segID:  segID,
				segOff: segOff,
				data:   append([]byte(nil), body[off:off+int(dlen)]...),
			}
			off += int(dlen)
		}
	}

	// 7. deadSegments
	nDS, ok := readU64()
	if !ok || off+int(nDS)*5 != len(body) {
		return nil, false, nil
	}
	if nDS > 0 {
		w.deadSegments = make([]segKey, nDS)
		for i := uint64(0); i < nDS; i++ {
			w.deadSegments[i] = segKey{
				isCold: body[off] != 0,
				segID:  binary.LittleEndian.Uint32(body[off+1 : off+5]),
			}
			off += 5
		}
	}

	return w, true, nil
}

// applyWAL performs Step 3 of Flush idempotently (also invoked during Open crash recovery).
// When fullTileDir / mid are non-nil (normal Flush path), gap-coalesced writes fill small
// <64KB gaps directly from RAM (and fall back to full sequential rewrite when >15% dirty).
// When nil (crash recovery), gap-coalesced writes fill small gaps via ReadAt.
func applyWAL(dbpath string, w *checkpointWAL, fullTileDir []uint64, faultHook func(string) error) error {
	var createdAny bool

	// 1. Apply tile_dir.dat deltas (8 bytes/entry).
	if err := applyTileDirFile(dbpath, w.sb.tileDirLen, w.tileDirDeltas, fullTileDir, &createdAny); err != nil {
		return err
	}

	// 2. Apply row8_roots.dat deltas (32 bytes/entry).
	if err := applyRow8File(dbpath, w.sb.row8Len, w.row8Deltas, &createdAny); err != nil {
		return err
	}

	if faultHook != nil {
		if err := faultHook("mid_step3_apply"); err != nil {
			return err
		}
	}

	// 3. Write top_tree.dat (full sequential write, <= 3 MB).
	{
		p := filepath.Join(dbpath, topTreeFileName)
		if _, err := os.Stat(p); os.IsNotExist(err) {
			createdAny = true
		}
		f, err := os.OpenFile(p, os.O_CREATE|os.O_RDWR|os.O_TRUNC, 0o600)
		if err != nil {
			return err
		}
		if _, err := f.Write(w.topAndTail); err != nil {
			_ = f.Close()
			return err
		}
		if err := f.Sync(); err != nil {
			_ = f.Close()
			return err
		}
		if err := f.Close(); err != nil {
			return err
		}
	}

	// 4. Apply block_counts.dat delta + truncate to numBlocks*4.
	{
		p := filepath.Join(dbpath, blockCountsFileName)
		if _, err := os.Stat(p); os.IsNotExist(err) {
			createdAny = true
		}
		f, err := os.OpenFile(p, os.O_CREATE|os.O_RDWR, 0o600)
		if err != nil {
			return err
		}
		if len(w.blockCountsDelta) > 0 {
			buf := make([]byte, len(w.blockCountsDelta)*4)
			for i, c := range w.blockCountsDelta {
				binary.LittleEndian.PutUint32(buf[i*4:], c)
			}
			if _, err := f.WriteAt(buf, int64(w.blockCountsFrom)*4); err != nil {
				_ = f.Close()
				return err
			}
		}
		if err := f.Truncate(int64(w.sb.numBlocks) * 4); err != nil {
			_ = f.Close()
			return err
		}
		if err := f.Sync(); err != nil {
			_ = f.Close()
			return err
		}
		if err := f.Close(); err != nil {
			return err
		}
	}

	// 5. Apply undo_idx.dat delta + truncate to numBlocks*8.
	{
		p := filepath.Join(dbpath, undoIdxFileName)
		if _, err := os.Stat(p); os.IsNotExist(err) {
			createdAny = true
		}
		f, err := os.OpenFile(p, os.O_CREATE|os.O_RDWR, 0o600)
		if err != nil {
			return err
		}
		if len(w.undoIdxDelta) > 0 {
			buf := make([]byte, len(w.undoIdxDelta)*8)
			for i, e := range w.undoIdxDelta {
				binary.LittleEndian.PutUint64(buf[i*8:], e)
			}
			if _, err := f.WriteAt(buf, int64(w.undoIdxFrom)*8); err != nil {
				_ = f.Close()
				return err
			}
		}
		if err := f.Truncate(int64(w.sb.numBlocks) * 8); err != nil {
			_ = f.Close()
			return err
		}
		if err := f.Sync(); err != nil {
			_ = f.Close()
			return err
		}
		if err := f.Close(); err != nil {
			return err
		}
	}

	// 6. Apply reorgUndoChunks if Undo shrunk below prevGen before this Flush.
	for _, ch := range w.reorgUndoChunks {
		p := undoSegPath(dbpath, ch.segID)
		if _, err := os.Stat(p); os.IsNotExist(err) {
			createdAny = true
		}
		f, err := os.OpenFile(p, os.O_CREATE|os.O_RDWR, 0o600)
		if err != nil {
			return err
		}
		if len(ch.data) > 0 {
			if _, err := f.WriteAt(ch.data, int64(ch.segOff)); err != nil {
				_ = f.Close()
				return err
			}
		}
		if err := f.Sync(); err != nil {
			_ = f.Close()
			return err
		}
		fadviseDontNeed(f, int64(ch.segOff), int64(len(ch.data)))
		if err := f.Close(); err != nil {
			return err
		}
	}

	if createdAny {
		if err := syncDir(dbpath); err != nil {
			return err
		}
	}
	return nil
}

func applyTileDirFile(dbpath string, targetLen uint64, deltas []tileDirDelta, fullTileDir []uint64, createdAny *bool) error {
	p := filepath.Join(dbpath, tileDirFileName)
	if _, err := os.Stat(p); os.IsNotExist(err) {
		*createdAny = true
	}
	f, err := os.OpenFile(p, os.O_CREATE|os.O_RDWR, 0o600)
	if err != nil {
		return err
	}
	defer func() { _ = f.Close() }()

	// If >15% of tileDir is dirty and we have fullTileDir in RAM, rewrite sequentially!
	if fullTileDir != nil && targetLen > 0 && uint64(len(deltas))*20 > targetLen*3 {
		bw := bufio.NewWriterSize(f, 1<<20)
		var buf [8]byte
		for i := uint64(0); i < targetLen; i++ {
			binary.LittleEndian.PutUint64(buf[:], fullTileDir[i])
			if _, err := bw.Write(buf[:]); err != nil {
				return err
			}
		}
		if err := bw.Flush(); err != nil {
			return err
		}
	} else if len(deltas) > 0 {
		// Sort ascending by tileID and coalesce runs with gap < writeCoalesceMaxGap.
		sorted := deltas
		if !slices.IsSortedFunc(sorted, func(a, b tileDirDelta) int {
			if a.tileID < b.tileID {
				return -1
			}
			if a.tileID > b.tileID {
				return 1
			}
			return 0
		}) {
			sorted = append([]tileDirDelta(nil), deltas...)
			slices.SortFunc(sorted, func(a, b tileDirDelta) int {
				if a.tileID < b.tileID {
					return -1
				}
				if a.tileID > b.tileID {
					return 1
				}
				return 0
			})
		}

		maxGapEntries := uint64(writeCoalesceMaxGap / 8)
		const maxSpanEntries = uint64(1 << 20 / 8) // 1 MiB
		var buf []byte
		for i := 0; i < len(sorted); {
			if sorted[i].tileID >= targetLen {
				break
			}
			startID := sorted[i].tileID
			endID := startID + 1
			j := i + 1
			for j < len(sorted) && sorted[j].tileID < targetLen {
				nextID := sorted[j].tileID
				if nextID > endID && (nextID-endID) > maxGapEntries {
					break
				}
				if (nextID+1)-startID > maxSpanEntries {
					break
				}
				endID = nextID + 1
				j++
			}

			spanLen := int(endID-startID) * 8
			if cap(buf) < spanLen {
				buf = make([]byte, spanLen)
			} else {
				buf = buf[:spanLen]
			}

			if fullTileDir != nil {
				for id := startID; id < endID; id++ {
					binary.LittleEndian.PutUint64(buf[int(id-startID)*8:], fullTileDir[id])
				}
			} else {
				// Crash recovery path: pre-fill any gap from existing file (past EOF = zeros).
				clear(buf)
				if j-i < int(endID-startID) {
					_, _ = f.ReadAt(buf, int64(startID)*8)
				}
				for k := i; k < j; k++ {
					binary.LittleEndian.PutUint64(buf[int(sorted[k].tileID-startID)*8:], sorted[k].entry)
				}
			}
			if _, err := f.WriteAt(buf, int64(startID)*8); err != nil {
				return err
			}
			i = j
		}
	}

	if err := f.Truncate(int64(targetLen) * 8); err != nil {
		return err
	}
	return f.Sync()
}

func applyRow8File(dbpath string, targetLen uint64, deltas []row8Delta, createdAny *bool) error {
	p := filepath.Join(dbpath, row8RootsFileName)
	if _, err := os.Stat(p); os.IsNotExist(err) {
		*createdAny = true
	}
	f, err := os.OpenFile(p, os.O_CREATE|os.O_RDWR, 0o600)
	if err != nil {
		return err
	}
	defer func() { _ = f.Close() }()

	if len(deltas) > 0 {
		sorted := deltas
		if !slices.IsSortedFunc(sorted, func(a, b row8Delta) int {
			if a.tileID < b.tileID {
				return -1
			}
			if a.tileID > b.tileID {
				return 1
			}
			return 0
		}) {
			sorted = append([]row8Delta(nil), deltas...)
			slices.SortFunc(sorted, func(a, b row8Delta) int {
				if a.tileID < b.tileID {
					return -1
				}
				if a.tileID > b.tileID {
					return 1
				}
				return 0
			})
		}

		maxGapEntries := uint64(writeCoalesceMaxGap / 32)
		const maxSpanEntries = uint64(1 << 20 / 32) // 1 MiB
		var buf []byte
		for i := 0; i < len(sorted); {
			if sorted[i].tileID >= targetLen {
				break
			}
			startID := sorted[i].tileID
			endID := startID + 1
			j := i + 1
			for j < len(sorted) && sorted[j].tileID < targetLen {
				nextID := sorted[j].tileID
				if nextID > endID && (nextID-endID) > maxGapEntries {
					break
				}
				if (nextID+1)-startID > maxSpanEntries {
					break
				}
				endID = nextID + 1
				j++
			}

			spanLen := int(endID-startID) * 32
			if cap(buf) < spanLen {
				buf = make([]byte, spanLen)
			} else {
				buf = buf[:spanLen]
			}

			clear(buf)
			if j-i < int(endID-startID) {
				_, _ = f.ReadAt(buf, int64(startID)*32)
			}
			for k := i; k < j; k++ {
				copy(buf[int(sorted[k].tileID-startID)*32:], sorted[k].root[:])
			}
			if _, err := f.WriteAt(buf, int64(startID)*32); err != nil {
				return err
			}
			i = j
		}
	}

	if err := f.Truncate(int64(targetLen) * 32); err != nil {
		return err
	}
	return f.Sync()
}

// finishStep5Cleanup truncates checkpoint.wal, truncates/unlinks shrunk undo segments,
// and unlinks dead compacted tile segments. Safe to re-run on crash recovery.
func finishStep5Cleanup(dbpath string, sb superblock, deadSegs []segKey, undoDepth uint64) error {
	// 1. Truncate checkpoint.wal to 0.
	walPath := filepath.Join(dbpath, walFileName)
	if f, err := os.OpenFile(walPath, os.O_RDWR, 0o600); err == nil {
		_ = f.Truncate(0)
		_ = f.Sync()
		_ = f.Close()
	}

	// 2. Truncate active undo segment back to sb.undoSegEnd and unlink undo segments > sb.undoSegID.
	if sb.undoSegEnd == 0 && sb.numBlocks == 0 {
		// Remove all undo segments if completely rewound to genesis.
		if entries, err := os.ReadDir(dbpath); err == nil {
			for _, de := range entries {
				if id, ok := parseUndoSegName(de.Name()); ok {
					_ = os.Remove(undoSegPath(dbpath, id))
				}
			}
		}
	} else {
		activeUndo := undoSegPath(dbpath, sb.undoSegID)
		if f, err := os.OpenFile(activeUndo, os.O_RDWR, 0o600); err == nil {
			if st, err := f.Stat(); err == nil && uint64(st.Size()) > sb.undoSegEnd {
				_ = f.Truncate(int64(sb.undoSegEnd))
				_ = f.Sync()
			}
			_ = f.Close()
		}
		if entries, err := os.ReadDir(dbpath); err == nil {
			for _, de := range entries {
				if id, ok := parseUndoSegName(de.Name()); ok && id > sb.undoSegID {
					_ = os.Remove(undoSegPath(dbpath, id))
				}
			}
		}
	}

	// 3. Unlink dead compacted tile segments.
	for _, k := range deadSegs {
		_ = os.Remove(tileSegPath(dbpath, k))
	}

	_ = undoDepth
	return syncDir(dbpath)
}

// detectLegacyForest returns an error if dbpath contains files from the legacy
// flat-file Forest format without a new superblock.
func detectLegacyForest(dbpath string) error {
	legacyNames := []string{"forest_data.dat", "forest_meta.dat", "forest_journal.dat"}
	for _, name := range legacyNames {
		if _, err := os.Stat(filepath.Join(dbpath, name)); err == nil {
			return fmt.Errorf("legacy forest database detected (%s in %s): "+
				"incompatible with new compact tile forest format; a clean resync is required",
				name, dbpath)
		}
	}
	return nil
}

// Open opens or creates a disk-backed Forest in dbpath, performing crash recovery
// if needed and rebuilding the live position index from live segments and inline
// 1-leaf tiles if posindex.dat is missing or stale.
func Open(dbpath string, opts ...Option) (*Forest, error) {
	if dbpath == "" {
		return nil, fmt.Errorf("dbpath must not be empty (use NewMemory for an in-memory forest)")
	}
	cfg := defaultOptions()
	for _, opt := range opts {
		if opt != nil {
			opt(&cfg)
		}
	}
	cfg.normalize()

	if err := os.MkdirAll(dbpath, 0o700); err != nil {
		return nil, fmt.Errorf("create forest dir %s: %w", dbpath, err)
	}

	sb, hasMeta, err := readLatestSuperblock(dbpath)
	if err != nil {
		return nil, err
	}
	if !hasMeta {
		if err := detectLegacyForest(dbpath); err != nil {
			return nil, err
		}
	}

	// Check checkpoint.wal for uncommitted or in-progress flush.
	wal, walValid, err := readCheckpointWAL(dbpath)
	if err != nil {
		return nil, err
	}
	if walValid && wal.sb.gen > sb.gen {
		// Crash occurred during Step 3 or 4: replay WAL idempotently, flip superblock, clean up!
		if err := applyWAL(dbpath, wal, nil, nil); err != nil {
			return nil, fmt.Errorf("replay checkpoint.wal (gen %d): %w", wal.sb.gen, err)
		}
		if err := writeSuperblock(dbpath, wal.sb); err != nil {
			return nil, fmt.Errorf("commit recovered superblock (gen %d): %w", wal.sb.gen, err)
		}
		if err := finishStep5Cleanup(dbpath, wal.sb, wal.deadSegments, cfg.undoDepth); err != nil {
			return nil, fmt.Errorf("cleanup after WAL replay: %w", err)
		}
		sb = wal.sb
		hasMeta = true
	} else {
		// No newer valid WAL: truncate any incomplete/stale WAL and truncate append-only
		// segment/undo tails back to prevGen's committed offsets.
		walPath := filepath.Join(dbpath, walFileName)
		if info, err := os.Stat(walPath); err == nil && info.Size() > 0 {
			if wf, err := os.OpenFile(walPath, os.O_RDWR, 0o600); err == nil {
				_ = wf.Truncate(0)
				_ = wf.Sync()
				_ = wf.Close()
			}
		}
		if err := truncateUncommittedTails(dbpath, sb); err != nil {
			return nil, fmt.Errorf("truncate uncommitted segment tails: %w", err)
		}
	}

	tileBudget, midBudget := splitCacheBudgets(cfg.maxCacheMemory)
	f := &Forest{
		dbpath:         dbpath,
		opts:           cfg,
		tiles:          newTileStore(dbpath, tileBudget),
		posIdx:         newPosIndex(cfg.expectedLiveLeaves),
		blockPrefix:    []uint64{0},
		undo:           newUndoLog(dbpath, cfg.undoDepth),
		pool:           newWorkerPool(cfg.workers),
		committedGen:   sb.gen,
		committedHash:  sb.bestHash,
		flushThreshold: computeFlushThreshold(cfg.maxCacheMemory),
	}
	f.mid.init(dbpath, midBudget, &f.top)

	if !hasMeta {
		return f, nil
	}

	// Load committed state into memory.
	f.numLeaves = sb.numLeaves
	f.numBlocks = sb.numBlocks
	f.tiles.hotSegID = sb.hotSegID
	f.tiles.hotSegEnd = sb.hotSegEnd
	f.tiles.coldSegID = sb.coldSegID
	f.tiles.coldSegEnd = sb.coldSegEnd

	f.undo.committedOnDisk = sb.numBlocks
	f.undo.committedLive = sb.numBlocks
	f.undo.prunedBefore = sb.undoPrunedBefore
	f.undo.activeSegID = sb.undoSegID
	f.undo.activeSegEnd = sb.undoSegEnd

	// 1. Load tile_dir.dat.
	if sb.tileDirLen > 0 {
		tdBytes, err := os.ReadFile(filepath.Join(dbpath, tileDirFileName))
		if err != nil {
			_ = f.closeHandlesOnly()
			return nil, fmt.Errorf("read %s: %w", tileDirFileName, err)
		}
		if uint64(len(tdBytes)) < sb.tileDirLen*8 {
			_ = f.closeHandlesOnly()
			return nil, fmt.Errorf("%s truncated: %d < %d", tileDirFileName, len(tdBytes), sb.tileDirLen*8)
		}
		f.tiles.tileDir = make([]uint64, sb.tileDirLen)
		for i := uint64(0); i < sb.tileDirLen; i++ {
			f.tiles.tileDir[i] = binary.LittleEndian.Uint64(tdBytes[i*8 : i*8+8])
		}
	}

	// 2. Load top_tree.dat (Tier-2 level 0 + partial tailTile) BEFORE warming
	// midTree so 1-live-tile inline Tier-1 chunks can reference f.top.levels[0].
	{
		ttBytes, err := os.ReadFile(filepath.Join(dbpath, topTreeFileName))
		if err != nil {
			_ = f.closeHandlesOnly()
			return nil, fmt.Errorf("read %s: %w", topTreeFileName, err)
		}
		if err := decodeTopAndTail(ttBytes, &f.top, &f.tailTile); err != nil {
			_ = f.closeHandlesOnly()
			return nil, err
		}
	}

	// 3. Attach row8_roots.dat to Tier-1 midTree and warm newest chunks up to budget.
	if err := f.mid.warmFromRow8OnOpen(f.pool, sb.row8Len); err != nil {
		_ = f.closeHandlesOnly()
		return nil, err
	}

	// 4. Load block_counts.dat -> blockPrefix.
	if sb.numBlocks > 0 {
		bcFile, err := os.Open(filepath.Join(dbpath, blockCountsFileName))
		if err != nil {
			_ = f.closeHandlesOnly()
			return nil, fmt.Errorf("open %s: %w", blockCountsFileName, err)
		}
		prefix, err := readBlockCountsFile(bcFile, int64(sb.numBlocks)*4)
		_ = bcFile.Close()
		if err != nil {
			_ = f.closeHandlesOnly()
			return nil, err
		}
		f.blockPrefix = prefix
	}

	// 5. Load undo_idx.dat.
	if sb.numBlocks > 0 {
		uiBytes, err := os.ReadFile(filepath.Join(dbpath, undoIdxFileName))
		if err != nil {
			_ = f.closeHandlesOnly()
			return nil, fmt.Errorf("read %s: %w", undoIdxFileName, err)
		}
		if uint64(len(uiBytes)) < sb.numBlocks*8 {
			_ = f.closeHandlesOnly()
			return nil, fmt.Errorf("%s truncated: %d < %d", undoIdxFileName, len(uiBytes), sb.numBlocks*8)
		}
		f.undo.undoIdx = make([]uint64, sb.numBlocks)
		for i := uint64(0); i < sb.numBlocks; i++ {
			f.undo.undoIdx[i] = binary.LittleEndian.Uint64(uiBytes[i*8 : i*8+8])
		}
	}

	// 6. Rebuild segStats from tileDir and unlink any unreferenced dead segments
	// left behind by a crash during Step 5!
	if err := f.tiles.rebuildSegStats(); err != nil {
		_ = f.closeHandlesOnly()
		return nil, err
	}
	if err := f.unlinkOrphanSegmentsLocked(sb); err != nil {
		_ = f.closeHandlesOnly()
		return nil, err
	}

	// 7. Load posindex.dat fast snapshot if matching (gen, bestHash) + CRC32C, else crash-rebuild!
	posSnapPath := filepath.Join(dbpath, posIndexFileName)
	loaded, err := f.posIdx.ReadSnapshot(posSnapPath, sb.gen, sb.bestHash)
	if err != nil {
		_ = f.closeHandlesOnly()
		return nil, fmt.Errorf("read %s: %w", posIndexFileName, err)
	}
	if !loaded {
		if err := f.rebuildPosIndexLocked(); err != nil {
			_ = f.closeHandlesOnly()
			return nil, fmt.Errorf("rebuild posindex: %w", err)
		}
	}

	return f, nil
}

// truncateUncommittedTails truncates active segment/undo files back to sb's committed
// offsets and deletes any newer segment/undo files created by a crashed Step 1.
func truncateUncommittedTails(dbpath string, sb superblock) error {
	entries, err := os.ReadDir(dbpath)
	if err != nil {
		return err
	}
	var unlinked bool
	for _, de := range entries {
		if de.IsDir() {
			continue
		}
		name := de.Name()
		if k, ok := parseTileSegName(name); ok {
			if !k.isCold {
				if k.segID > sb.hotSegID {
					_ = os.Remove(filepath.Join(dbpath, name))
					unlinked = true
				} else if k.segID == sb.hotSegID {
					if f, err := os.OpenFile(filepath.Join(dbpath, name), os.O_RDWR, 0o600); err == nil {
						if st, err := f.Stat(); err == nil && uint64(st.Size()) > sb.hotSegEnd {
							_ = f.Truncate(int64(sb.hotSegEnd))
							_ = f.Sync()
						}
						_ = f.Close()
					}
				}
			} else {
				if k.segID > sb.coldSegID {
					_ = os.Remove(filepath.Join(dbpath, name))
					unlinked = true
				} else if k.segID == sb.coldSegID {
					if f, err := os.OpenFile(filepath.Join(dbpath, name), os.O_RDWR, 0o600); err == nil {
						if st, err := f.Stat(); err == nil && uint64(st.Size()) > sb.coldSegEnd {
							_ = f.Truncate(int64(sb.coldSegEnd))
							_ = f.Sync()
						}
						_ = f.Close()
					}
				}
			}
			continue
		}
		if uid, ok := parseUndoSegName(name); ok {
			if uid > sb.undoSegID {
				_ = os.Remove(filepath.Join(dbpath, name))
				unlinked = true
			} else if uid == sb.undoSegID {
				if f, err := os.OpenFile(filepath.Join(dbpath, name), os.O_RDWR, 0o600); err == nil {
					if st, err := f.Stat(); err == nil && uint64(st.Size()) > sb.undoSegEnd {
						_ = f.Truncate(int64(sb.undoSegEnd))
						_ = f.Sync()
					}
					_ = f.Close()
				}
			}
		}
	}
	if unlinked {
		return syncDir(dbpath)
	}
	return nil
}

// unlinkOrphanSegmentsLocked removes closed hot/cold segment files that have 0 live
// bytes in tileDir (e.g., left behind by a crash during Step 5 of Flush).
func (f *Forest) unlinkOrphanSegmentsLocked(sb superblock) error {
	var unlinked bool
	for k, st := range f.tiles.segStats {
		if st.liveBytes != 0 {
			continue
		}
		if (!k.isCold && k.segID == sb.hotSegID) || (k.isCold && k.segID == sb.coldSegID) {
			continue
		}
		_ = f.tiles.closeSegFile(k)
		if err := os.Remove(tileSegPath(f.dbpath, k)); err == nil || os.IsNotExist(err) {
			delete(f.tiles.segStats, k)
			unlinked = true
		}
	}
	if unlinked {
		return syncDir(f.dbpath)
	}
	return nil
}

// rebuildPosIndexLocked rebuilds the 256-sharded live position index in parallel
// across CPU cores after an unclean crash from:
//  1. Live multi-leaf segment records (hot_seg_*, cold_seg_*), filtered strictly
//     by tileDir[rec.tileID] == makeDiskDirEntry(isCold, liveCount, recOff, segID)
//     so stale overwritten records awaiting compaction are skipped,
//  2. Full 1-leaf inline tiles from tileDir + Tier-1 midTree row-8 roots, AND
//  3. Partial tail tile leaves from f.tailTile.
func (f *Forest) rebuildPosIndexLocked() error {
	f.posIdx.Clear()
	if f.numLeaves == 0 {
		return nil
	}

	type liveEntry struct {
		hash   utreexo.Hash
		packed uint64
	}

	// Collect all active segment files referenced by tileDir.
	var segKeys []segKey
	for k, st := range f.tiles.segStats {
		if st.liveBytes > 0 {
			segKeys = append(segKeys, k)
		}
	}

	// Parallel scan of live segments: each worker scans one segment sequentially
	// and buckets live entries into 256 shard slices!
	segBuckets := make([][posShardCount][]liveEntry, len(segKeys))
	var scanErr atomic.Value

	f.pool.parallelFor(len(segKeys), 1, func(_ int, si int) {
		if scanErr.Load() != nil {
			return
		}
		k := segKeys[si]
		sf, err := os.Open(tileSegPath(f.dbpath, k))
		if err != nil {
			scanErr.CompareAndSwap(nil, fmt.Errorf("open segment %+v for rebuild: %w", k, err))
			return
		}
		defer func() { _ = sf.Close() }()

		info, err := sf.Stat()
		if err != nil {
			scanErr.CompareAndSwap(nil, err)
			return
		}
		segSize := uint64(info.Size())
		// Clamp active segment to committed end offset.
		if !k.isCold && k.segID == f.tiles.hotSegID && segSize > f.tiles.hotSegEnd {
			segSize = f.tiles.hotSegEnd
		} else if k.isCold && k.segID == f.tiles.coldSegID && segSize > f.tiles.coldSegEnd {
			segSize = f.tiles.coldSegEnd
		}

		br := bufio.NewReaderSize(io.LimitReader(sf, int64(segSize)), 2<<20)
		var recBuf [tileRecHeaderSize + tileLeaves*32 + 32]byte
		var off uint64
		buckets := &segBuckets[si]

		for off+tileRecHeaderSize <= segSize {
			if _, err := io.ReadFull(br, recBuf[:tileRecHeaderSize]); err != nil {
				if errors.Is(err, io.EOF) {
					break
				}
				scanErr.CompareAndSwap(nil, fmt.Errorf("read header %+v@%d: %w", k, off, err))
				return
			}
			tid := binary.LittleEndian.Uint64(recBuf[0:8])
			liveCount := binary.LittleEndian.Uint32(recBuf[40:44])
			if liveCount < 2 || liveCount > tileLeaves {
				scanErr.CompareAndSwap(nil, fmt.Errorf("corrupt segment %+v@%d liveCount=%d", k, off, liveCount))
				return
			}
			aligned := tileRecordAlignedSize(uint16(liveCount))
			if _, err := io.ReadFull(br, recBuf[tileRecHeaderSize:int(aligned)]); err != nil {
				scanErr.CompareAndSwap(nil, fmt.Errorf("read payload %+v@%d: %w", k, off, err))
				return
			}

			// Filter strictly against tileDir[tid] to skip stale overwritten records!
			expectedEntry := makeDiskDirEntry(k.isCold, uint16(liveCount), off, k.segID)
			if tid < uint64(len(f.tiles.tileDir)) && f.tiles.tileDir[tid] == expectedEntry {
				_, ct, err := decodeTileRecord(recBuf[:tileRecordRawSize(uint16(liveCount))], tid, true)
				if err != nil {
					scanErr.CompareAndSwap(nil, fmt.Errorf("corrupt live record %+v@%d: %w", k, off, err))
					return
				}
				// Scatter live leaves of this tile into shard buckets.
				leafBase := tid << tileRows
				hIdx := 0
				for w := 0; w < 4; w++ {
					word := ct.mask[w]
					for word != 0 {
						bit := bits.TrailingZeros64(word)
						lp := leafBase + uint64(w*64+bit)
						addIdx, err := deriveAddIndex(f.blockPrefix, lp)
						if err != nil {
							scanErr.CompareAndSwap(nil, err)
							return
						}
						h := ct.hashes[hIdx]
						buckets[h[0]] = append(buckets[h[0]], liveEntry{
							hash:   h,
							packed: packPosAddIndex(lp, addIdx),
						})
						hIdx++
						word &= word - 1
					}
				}
			}

			off += aligned
		}
	})
	if v := scanErr.Load(); v != nil {
		return v.(error)
	}

	// Collect inline 1-leaf tiles from tileDir + row8_roots.dat (streamed in
	// gap-coalesced <=1 MiB windows so crash rebuild never thrashes midTree LRU)
	// AND partial tailTile leaves.
	type inlineTileRef struct {
		tid      uint64
		localIdx uint8
	}
	var inlineRefs []inlineTileRef
	for tid, entry := range f.tiles.tileDir {
		if isInlineDirEntry(entry) {
			inlineRefs = append(inlineRefs, inlineTileRef{
				tid:      uint64(tid),
				localIdx: inlineDirLocalIdx(entry),
			})
		}
	}

	var extraBuckets [posShardCount][]liveEntry
	if len(inlineRefs) > 0 {
		rf, err := os.Open(filepath.Join(f.dbpath, row8RootsFileName))
		if err != nil {
			return fmt.Errorf("open %s for posindex rebuild: %w", row8RootsFileName, err)
		}
		const maxGapTiles = uint64(writeCoalesceMaxGap / 32)
		const maxWinTiles = uint64(1 << 20 / 32) // 1 MiB
		var winBuf []byte
		for i := 0; i < len(inlineRefs); {
			startTid := inlineRefs[i].tid
			endTid := startTid + 1
			j := i + 1
			for j < len(inlineRefs) {
				nextTid := inlineRefs[j].tid
				if nextTid-endTid > maxGapTiles || (nextTid+1)-startTid > maxWinTiles {
					break
				}
				endTid = nextTid + 1
				j++
			}
			wantBytes := int(endTid-startTid) * 32
			if cap(winBuf) < wantBytes {
				winBuf = make([]byte, wantBytes)
			} else {
				winBuf = winBuf[:wantBytes]
			}
			if _, err := rf.ReadAt(winBuf, int64(startTid)*32); err != nil {
				_ = rf.Close()
				return fmt.Errorf("read %s for posindex rebuild [%d..%d): %w", row8RootsFileName, startTid, endTid, err)
			}
			for k := i; k < j; k++ {
				ref := inlineRefs[k]
				off := int(ref.tid-startTid) * 32
				h := *(*utreexo.Hash)(winBuf[off : off+32])
				if h == emptyHash {
					continue
				}
				lp := (ref.tid << tileRows) | uint64(ref.localIdx)
				addIdx, err := deriveAddIndex(f.blockPrefix, lp)
				if err != nil {
					_ = rf.Close()
					return err
				}
				extraBuckets[h[0]] = append(extraBuckets[h[0]], liveEntry{
					hash:   h,
					packed: packPosAddIndex(lp, addIdx),
				})
			}
			i = j
		}
		_ = rf.Close()
	}

	if tailRem := f.numLeaves & (tileLeaves - 1); tailRem != 0 {
		tailBase := (f.numLeaves >> tileRows) << tileRows
		for w := 0; w < 4; w++ {
			word := f.tailTile.m0[w]
			for word != 0 {
				bit := bits.TrailingZeros64(word)
				lp := tailBase + uint64(w*64+bit)
				h := f.tailTile.leafHash(uint8(w*64 + bit))
				addIdx, err := deriveAddIndex(f.blockPrefix, lp)
				if err != nil {
					return err
				}
				extraBuckets[h[0]] = append(extraBuckets[h[0]], liveEntry{
					hash:   h,
					packed: packPosAddIndex(lp, addIdx),
				})
				word &= word - 1
			}
		}
	}

	// Parallel insert into all 256 posIdx shards (disjoint shards, zero locks!).
	var insErr atomic.Value
	f.pool.parallelFor(posShardCount, 4, func(_ int, s int) {
		if insErr.Load() != nil {
			return
		}
		sh := &f.posIdx.shards[s]
		// Pre-size shard to exact total live entries in this shard to avoid repeated doublings!
		total := uint64(len(extraBuckets[s]))
		for si := range segBuckets {
			total += uint64(len(segBuckets[si][s]))
		}
		if total > 0 {
			needSlots := (total*5 + 3) / 4
			if capNeeded := nextPow2(needSlots); capNeeded > uint64(len(sh.slots)) {
				sh.init(capNeeded)
			}
		}
		for si := range segBuckets {
			for _, e := range segBuckets[si][s] {
				if err := sh.insert(e.hash, e.packed, f.readLeafHashLocked); err != nil {
					insErr.CompareAndSwap(nil, err)
					return
				}
			}
		}
		for _, e := range extraBuckets[s] {
			if err := sh.insert(e.hash, e.packed, f.readLeafHashLocked); err != nil {
				insErr.CompareAndSwap(nil, err)
				return
			}
		}
	})
	if v := insErr.Load(); v != nil {
		return v.(error)
	}
	return nil
}

// --- 2-Phase Copy-on-Write Flush, Compaction, Consistency Hash & Close ---

// FlushNeeded reports whether uncommitted dirty tiles or undo records exceed the
// cache flush threshold and should be persisted via Flush. It is lock-free so
// callers can poll it without blocking while ApplyBatch holds f.mu.Lock().
func (f *Forest) FlushNeeded() bool {
	if f.dbpath == "" {
		return false
	}
	return f.flushPendingBytes.Load() >= f.flushThreshold
}

// ReadConsistencyHash returns the last committed bestHash persisted by Flush or Close.
func (f *Forest) ReadConsistencyHash() ([32]byte, error) {
	f.mu.RLock()
	defer f.mu.RUnlock()
	return f.committedHash, nil
}

// Flush commits all pending state atomically to disk under bestHash using the
// 2-phase Copy-on-Write protocol (append segments + synchronous compaction ->
// checkpoint.wal -> apply deltas -> alternating superblock flip -> cleanup).
func (f *Forest) Flush(bestHash [32]byte) error {
	f.mu.Lock()
	defer f.mu.Unlock()
	return f.flushLocked(bestHash)
}

func (f *Forest) flushLocked(bestHash [32]byte) error {
	if f.dbpath == "" {
		f.committedHash = bestHash
		return nil
	}

	numFullTiles := f.numLeaves >> tileRows
	prevTileDirLen := uint64(len(f.tiles.tileDir))

	// Snapshot mutable in-memory metadata so a fault-injected failure leaves
	// no broken handles (in real crashes the process exits; tests reopen fresh).
	newGen := f.committedGen + 1
	hotSegID := f.tiles.hotSegID
	hotSegEnd := f.tiles.hotSegEnd
	coldSegID := f.tiles.coldSegID
	coldSegEnd := f.tiles.coldSegEnd

	// Track newly created files and modified segment files for Step-1 fsync.
	var createdDirEntry bool
	modifiedSegs := make(map[segKey]*os.File)

	// Buffer sequential tile appends per hot/cold stream in 4 MiB chunks to
	// avoid millions of per-tile WriteAt syscalls during large flushes.
	const tileFlushBufSize = 4 << 20
	type segWriteBuf struct {
		key     segKey
		file    *os.File
		baseOff uint64
		buf     []byte
	}
	var hotBuf, coldBuf segWriteBuf
	flushSegBuf := func(wb *segWriteBuf) error {
		if len(wb.buf) == 0 {
			return nil
		}
		if _, err := wb.file.WriteAt(wb.buf, int64(wb.baseOff)); err != nil {
			return err
		}
		wb.baseOff += uint64(len(wb.buf))
		wb.buf = wb.buf[:0]
		return nil
	}

	appendTileRecord := func(isCold bool, rec []byte) (segKey, uint64, error) {
		var segID *uint32
		var segEnd *uint64
		var wb *segWriteBuf
		if isCold {
			segID = &coldSegID
			segEnd = &coldSegEnd
			wb = &coldBuf
		} else {
			segID = &hotSegID
			segEnd = &hotSegEnd
			wb = &hotBuf
		}
		if *segEnd > 0 && *segEnd+uint64(len(rec)) > f.tiles.segRollSize {
			if err := flushSegBuf(wb); err != nil {
				return segKey{}, 0, err
			}
			*segID++
			*segEnd = 0
			wb.file = nil
		}
		k := segKey{isCold: isCold, segID: *segID}
		if wb.file == nil || wb.key != k {
			if err := flushSegBuf(wb); err != nil {
				return segKey{}, 0, err
			}
			f.tiles.cacheMu.Lock()
			sf, created, err := f.tiles.getSegFileLocked(k, true)
			f.tiles.cacheMu.Unlock()
			if err != nil {
				return segKey{}, 0, err
			}
			if created {
				createdDirEntry = true
			}
			wb.key = k
			wb.file = sf
			wb.baseOff = *segEnd
			wb.buf = wb.buf[:0]
			modifiedSegs[k] = sf
		}
		off := *segEnd
		if len(wb.buf) > 0 && len(wb.buf)+len(rec) > tileFlushBufSize {
			if err := flushSegBuf(wb); err != nil {
				return segKey{}, 0, err
			}
		}
		if wb.buf == nil {
			wb.buf = make([]byte, 0, tileFlushBufSize)
		}
		wb.buf = append(wb.buf, rec...)
		*segEnd = off + uint64(len(rec))
		if len(wb.buf) >= tileFlushBufSize {
			if err := flushSegBuf(wb); err != nil {
				return segKey{}, 0, err
			}
		}
		return k, off, nil
	}

	// Build a temporary working copy of tileDir updates (applied to in-RAM tileDir
	// ONLY after Step 4 commits, OR maintained cleanly in tileDirDeltas).
	// For O(1) lookup during compaction inside Step 1, track pending tileDir overrides.
	pendingDir := make(map[uint64]uint64, len(f.tiles.dirty))
	getWorkingDir := func(tid uint64) uint64 {
		if e, ok := pendingDir[tid]; ok {
			return e
		}
		if tid < uint64(len(f.tiles.tileDir)) {
			return f.tiles.tileDir[tid]
		}
		return 0
	}

	// Sort dirty tile IDs ascending for sequential disk layout & cache locality.
	dirtyIDs := make([]uint64, 0, len(f.tiles.dirty))
	for tid := range f.tiles.dirty {
		if tid < numFullTiles {
			dirtyIDs = append(dirtyIDs, tid)
		}
	}
	slices.Sort(dirtyIDs)

	var recBuf []byte
	hotThreshold := uint64(0)
	if numFullTiles > hotWindowTiles {
		hotThreshold = numFullTiles - hotWindowTiles
	}

	// Step 1A: Append dirty multi-leaf tiles to hot/cold segments; encode 0/1-leaf tiles inline!
	for _, tid := range dirtyIDs {
		ct := f.tiles.dirty[tid]
		n := len(ct.hashes)
		switch n {
		case 0:
			pendingDir[tid] = 0
		case 1:
			localIdx := uint8(ct.mask.firstSet())
			pendingDir[tid] = makeInlineDirEntry(localIdx)
		default:
			// Route young tiles to hot stream; ancient or previously-cold tiles to cold stream.
			prev := getWorkingDir(tid)
			isCold := tid < hotThreshold || (prev != 0 && !isInlineDirEntry(prev) && (prev&tileDirColdBit) != 0)
			recBuf = encodeTileRecord(recBuf[:0], tid, ct.mask, ct.hashes)
			k, off, err := appendTileRecord(isCold, recBuf)
			if err != nil {
				return fmt.Errorf("flush append tile %d: %w", tid, err)
			}
			pendingDir[tid] = makeDiskDirEntry(k.isCold, uint16(n), off, k.segID)
		}
	}

	// Compute projected per-segment live bytes after dirty updates + any Undo truncation
	// so we can synchronously compact sparse closed segments in Step 1B!
	projectedStats := make(map[segKey]segStat, len(f.tiles.segStats)+4)
	for k, st := range f.tiles.segStats {
		projectedStats[k] = *st
	}
	applyStatDelta := func(oldE, newE uint64) {
		if oldE != 0 && !isInlineDirEntry(oldE) {
			isCold, lc, _, sid := unpackDiskDirEntry(oldE)
			k := segKey{isCold: isCold, segID: sid}
			st := projectedStats[k]
			sz := tileRecordAlignedSize(lc)
			if st.liveBytes >= sz {
				st.liveBytes -= sz
			} else {
				st.liveBytes = 0
			}
			projectedStats[k] = st
		}
		if newE != 0 && !isInlineDirEntry(newE) {
			isCold, lc, off, sid := unpackDiskDirEntry(newE)
			k := segKey{isCold: isCold, segID: sid}
			st := projectedStats[k]
			sz := tileRecordAlignedSize(lc)
			st.liveBytes += sz
			if end := off + sz; end > st.totalBytes {
				st.totalBytes = end
			}
			projectedStats[k] = st
		}
	}
	for tid, newE := range pendingDir {
		var oldE uint64
		if tid < prevTileDirLen {
			oldE = f.tiles.tileDir[tid]
		}
		applyStatDelta(oldE, newE)
	}
	// Account for tiles truncated away if Undo shrank numFullTiles below prevTileDirLen.
	for tid := numFullTiles; tid < prevTileDirLen; tid++ {
		applyStatDelta(f.tiles.tileDir[tid], 0)
	}

	// Step 1B: Synchronous generational compaction of eligible closed segments!
	// Closed hot segments: compact if liveBytes*2 < totalBytes (<50% live), promoting survivors to cold.
	// Closed cold segments: compact if liveBytes*5 < totalBytes*2 (<40% live), relocating to active cold.
	var deadSegments []segKey
	var compactCandidates []segKey
	for k, st := range projectedStats {
		if (!k.isCold && k.segID == hotSegID) || (k.isCold && k.segID == coldSegID) {
			continue // never compact the active append segment
		}
		if st.totalBytes == 0 {
			continue
		}
		if st.liveBytes == 0 {
			deadSegments = append(deadSegments, k)
			continue
		}
		if (!k.isCold && st.liveBytes*2 < st.totalBytes) ||
			(k.isCold && st.liveBytes*5 < st.totalBytes*2) {
			compactCandidates = append(compactCandidates, k)
		}
	}
	slices.SortFunc(compactCandidates, func(a, b segKey) int {
		if a.isCold != b.isCold {
			if !a.isCold {
				return -1
			}
			return 1
		}
		if a.segID < b.segID {
			return -1
		}
		if a.segID > b.segID {
			return 1
		}
		return 0
	})

	for _, ck := range compactCandidates {
		sf, err := os.Open(tileSegPath(f.dbpath, ck))
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			return fmt.Errorf("open compact candidate %+v: %w", ck, err)
		}
		info, err := sf.Stat()
		if err != nil {
			_ = sf.Close()
			return err
		}
		segSize := uint64(info.Size())
		br := bufio.NewReaderSize(sf, 1<<20)
		var scanBuf [tileRecHeaderSize + tileLeaves*32 + 32]byte
		var off uint64
		for off+tileRecHeaderSize <= segSize {
			if _, err := io.ReadFull(br, scanBuf[:tileRecHeaderSize]); err != nil {
				if errors.Is(err, io.EOF) {
					break
				}
				_ = sf.Close()
				return fmt.Errorf("compact read header %+v@%d: %w", ck, off, err)
			}
			tid := binary.LittleEndian.Uint64(scanBuf[0:8])
			liveCount := binary.LittleEndian.Uint32(scanBuf[40:44])
			aligned := tileRecordAlignedSize(uint16(liveCount))
			if _, err := io.ReadFull(br, scanBuf[tileRecHeaderSize:int(aligned)]); err != nil {
				_ = sf.Close()
				return fmt.Errorf("compact read payload %+v@%d: %w", ck, off, err)
			}

			expectedEntry := makeDiskDirEntry(ck.isCold, uint16(liveCount), off, ck.segID)
			if tid < numFullTiles && getWorkingDir(tid) == expectedEntry {
				// Live survivor: promote directly into the cold stream!
				newK, newOff, err := appendTileRecord(true, scanBuf[:aligned])
				if err != nil {
					_ = sf.Close()
					return fmt.Errorf("compact promote tile %d: %w", tid, err)
				}
				newEntry := makeDiskDirEntry(true, uint16(liveCount), newOff, newK.segID)
				applyStatDelta(expectedEntry, newEntry)
				pendingDir[tid] = newEntry
			}
			off += aligned
		}
		_ = sf.Close()
		deadSegments = append(deadSegments, ck)
	}

	if err := flushSegBuf(&hotBuf); err != nil {
		return fmt.Errorf("flush hot tile segment buffer: %w", err)
	}
	if err := flushSegBuf(&coldBuf); err != nil {
		return fmt.Errorf("flush cold tile segment buffer: %w", err)
	}

	// Step 1C: Prepare undo records (append directly only when NOT reorged below prevGen!).
	isReorg := f.undo.reorgedCommitted()
	undoSegID := f.undo.activeSegID
	undoSegEnd := f.undo.activeSegEnd
	var undoIdxFrom uint64
	var undoIdxDelta []uint64
	var reorgUndoChunks []reorgUndoChunk
	var modifiedUndoFiles []*os.File
	var fadviseUndoSpans []struct {
		f      *os.File
		off    int64
		length int64
	}

	if !isReorg {
		undoIdxFrom = f.undo.committedOnDisk
		if len(f.undo.pending) > 0 {
			undoIdxDelta = make([]uint64, len(f.undo.pending))
			var curBuf []byte
			curSegStart := undoSegEnd
			flushCurUndoBuf := func() error {
				if len(curBuf) == 0 {
					return nil
				}
				p := undoSegPath(f.dbpath, undoSegID)
				if _, err := os.Stat(p); os.IsNotExist(err) {
					createdDirEntry = true
				}
				uf, err := f.undo.getSegFile(undoSegID)
				if err != nil {
					return err
				}
				if _, err := uf.WriteAt(curBuf, int64(curSegStart)); err != nil {
					return err
				}
				modifiedUndoFiles = append(modifiedUndoFiles, uf)
				fadviseUndoSpans = append(fadviseUndoSpans, struct {
					f      *os.File
					off    int64
					length int64
				}{f: uf, off: int64(curSegStart), length: int64(len(curBuf))})
				curBuf = curBuf[:0]
				return nil
			}

			var lenBuf [4]byte
			for i, rec := range f.undo.pending {
				recTotal := uint64(4 + len(rec))
				if undoSegEnd > 0 && int64(undoSegEnd+recTotal) > undoSegRollSize {
					if err := flushCurUndoBuf(); err != nil {
						return fmt.Errorf("flush undo seg %d: %w", undoSegID, err)
					}
					undoSegID++
					undoSegEnd = 0
					curSegStart = 0
				}
				undoIdxDelta[i] = packUndoIdx(undoSegID, undoSegEnd)
				binary.LittleEndian.PutUint32(lenBuf[:], uint32(len(rec)))
				curBuf = append(curBuf, lenBuf[:]...)
				curBuf = append(curBuf, rec...)
				undoSegEnd += recTotal
			}
			if err := flushCurUndoBuf(); err != nil {
				return fmt.Errorf("flush undo seg %d: %w", undoSegID, err)
			}
		}
	} else {
		// Reorged below committedOnDisk: NEVER touch prevGen's undo_seg_*.dat in Step 1!
		// Route replacement undo bytes through checkpoint.wal (applied in Step 3).
		undoIdxFrom = f.undo.committedLive
		if f.undo.committedLive == 0 {
			undoSegID = 0
			undoSegEnd = 0
		} else {
			undoSegID, undoSegEnd = unpackUndoIdx(f.undo.undoIdx[f.undo.committedLive])
		}

		if len(f.undo.pending) > 0 {
			undoIdxDelta = make([]uint64, len(f.undo.pending))
			var curChunk reorgUndoChunk
			curChunk.segID = undoSegID
			curChunk.segOff = undoSegEnd

			var lenBuf [4]byte
			for i, rec := range f.undo.pending {
				recTotal := uint64(4 + len(rec))
				if undoSegEnd > 0 && int64(undoSegEnd+recTotal) > undoSegRollSize {
					if len(curChunk.data) > 0 {
						reorgUndoChunks = append(reorgUndoChunks, curChunk)
					}
					undoSegID++
					undoSegEnd = 0
					curChunk = reorgUndoChunk{segID: undoSegID, segOff: 0}
				}
				undoIdxDelta[i] = packUndoIdx(undoSegID, undoSegEnd)
				binary.LittleEndian.PutUint32(lenBuf[:], uint32(len(rec)))
				curChunk.data = append(curChunk.data, lenBuf[:]...)
				curChunk.data = append(curChunk.data, rec...)
				undoSegEnd += recTotal
			}
			if len(curChunk.data) > 0 {
				reorgUndoChunks = append(reorgUndoChunks, curChunk)
			}
		}
	}

	// Fsync all Step-1 appended tile segments and non-reorg undo segments (+ dirfd if created).
	for _, sf := range modifiedSegs {
		if err := sf.Sync(); err != nil {
			return fmt.Errorf("fsync tile segment: %w", err)
		}
	}
	for _, uf := range modifiedUndoFiles {
		if err := uf.Sync(); err != nil {
			return fmt.Errorf("fsync undo segment: %w", err)
		}
	}
	for _, sp := range fadviseUndoSpans {
		fadviseDontNeed(sp.f, sp.off, sp.length)
	}
	if createdDirEntry {
		if err := syncDir(f.dbpath); err != nil {
			return fmt.Errorf("syncDir step 1: %w", err)
		}
	}

	if f.faultHook != nil {
		if err := f.faultHook("after_step1_segments"); err != nil {
			return err
		}
	}

	// Build updated in-memory undoIdx preview for WithUndoDepth pruning calculation.
	newPrunedBefore := f.undo.prunedBefore
	var expiredUndoSegs []uint32
	if f.opts.undoDepth > 0 && f.numBlocks > f.opts.undoDepth {
		keepFrom := f.numBlocks - f.opts.undoDepth
		var keepEntry uint64
		if keepFrom < undoIdxFrom {
			keepEntry = f.undo.undoIdx[keepFrom]
		} else if keepFrom-undoIdxFrom < uint64(len(undoIdxDelta)) {
			keepEntry = undoIdxDelta[keepFrom-undoIdxFrom]
		}
		if keepEntry != 0 || keepFrom == 0 {
			keepSegID, _ := unpackUndoIdx(keepEntry)
			// Advance newPrunedBefore to the first block residing in keepSegID.
			for b := newPrunedBefore; b < keepFrom; b++ {
				var e uint64
				if b < undoIdxFrom {
					e = f.undo.undoIdx[b]
				} else {
					e = undoIdxDelta[b-undoIdxFrom]
				}
				if e == ^uint64(0) {
					newPrunedBefore = b + 1
					continue
				}
				sid, _ := unpackUndoIdx(e)
				if sid < keepSegID {
					newPrunedBefore = b + 1
				} else {
					break
				}
			}
			// Find on-disk undo segments strictly older than keepSegID to unlink in Step 5.
			if entries, err := os.ReadDir(f.dbpath); err == nil {
				for _, de := range entries {
					if uid, ok := parseUndoSegName(de.Name()); ok && uid < keepSegID {
						expiredUndoSegs = append(expiredUndoSegs, uid)
					}
				}
			}
		}
	}

	// Prepare WAL deltas.
	tileDirDeltas := make([]tileDirDelta, 0, len(pendingDir))
	for tid, e := range pendingDir {
		if tid < numFullTiles {
			tileDirDeltas = append(tileDirDeltas, tileDirDelta{tileID: tid, entry: e})
		}
	}
	slices.SortFunc(tileDirDeltas, func(a, b tileDirDelta) int {
		if a.tileID < b.tileID {
			return -1
		}
		if a.tileID > b.tileID {
			return 1
		}
		return 0
	})

	row8Deltas := make([]row8Delta, 0, len(f.tiles.dirtyRow8))
	for tid, r := range f.tiles.dirtyRow8 {
		if tid < numFullTiles {
			row8Deltas = append(row8Deltas, row8Delta{tileID: tid, root: r})
		}
	}
	slices.SortFunc(row8Deltas, func(a, b row8Delta) int {
		if a.tileID < b.tileID {
			return -1
		}
		if a.tileID > b.tileID {
			return 1
		}
		return 0
	})

	bcFrom := undoIdxFrom
	var bcDelta []uint32
	if f.numBlocks > bcFrom {
		bcDelta = make([]uint32, f.numBlocks-bcFrom)
		for i := range bcDelta {
			b := bcFrom + uint64(i)
			bcDelta[i] = uint32(f.blockPrefix[b+1] - f.blockPrefix[b])
		}
	}

	wal := &checkpointWAL{
		sb: superblock{
			gen:              newGen,
			bestHash:         bestHash,
			numLeaves:        f.numLeaves,
			numBlocks:        f.numBlocks,
			hotSegID:         hotSegID,
			hotSegEnd:        hotSegEnd,
			coldSegID:        coldSegID,
			coldSegEnd:       coldSegEnd,
			undoSegID:        undoSegID,
			undoSegEnd:       undoSegEnd,
			undoPrunedBefore: newPrunedBefore,
			tileDirLen:       numFullTiles,
			row8Len:          numFullTiles,
		},
		tileDirDeltas:    tileDirDeltas,
		row8Deltas:       row8Deltas,
		topAndTail:       encodeTopAndTail(&f.top, &f.tailTile),
		blockCountsFrom:  bcFrom,
		blockCountsDelta: bcDelta,
		undoIdxFrom:      undoIdxFrom,
		undoIdxDelta:     undoIdxDelta,
		reorgUndoChunks:  reorgUndoChunks,
		deadSegments:     deadSegments,
	}

	// Step 2: Write & fsync checkpoint.wal.
	if f.faultHook != nil {
		if err := f.faultHook("mid_step2_wal"); err != nil {
			_ = writeCheckpointWAL(f.dbpath, wal, true)
			return err
		}
	}
	if err := writeCheckpointWAL(f.dbpath, wal, false); err != nil {
		return fmt.Errorf("write checkpoint.wal: %w", err)
	}
	if f.faultHook != nil {
		if err := f.faultHook("after_step2_wal"); err != nil {
			return err
		}
	}

	// Build full updated tileDir slice for Step 3 fast sequential / gap-coalesced apply.
	// Copy to a fresh slice when faultHook is installed so injected failures never mutate in-RAM tileDir.
	newTileDir := f.tiles.tileDir
	if f.faultHook != nil || uint64(len(newTileDir)) < numFullTiles {
		grown := make([]uint64, numFullTiles)
		copy(grown, newTileDir)
		newTileDir = grown
	} else if uint64(len(newTileDir)) > numFullTiles {
		newTileDir = newTileDir[:numFullTiles]
	}
	for _, d := range tileDirDeltas {
		newTileDir[d.tileID] = d.entry
	}

	// Step 3: Close read-only row8_roots handle before updating/truncating it
	// (required on Windows and keeps handle state clean), then apply WAL deltas
	// to tile_dir.dat, row8_roots.dat, top_tree.dat, block_counts.dat,
	// undo_idx.dat, and optional reorgUndoChunks -> fsync.
	_ = f.mid.closeRow8File()
	if err := applyWAL(f.dbpath, wal, newTileDir, f.faultHook); err != nil {
		return fmt.Errorf("apply checkpoint.wal: %w", err)
	}
	if f.faultHook != nil {
		if err := f.faultHook("after_step3_apply"); err != nil {
			return err
		}
	}

	// Step 4: Flip alternating superblock in meta.dat -> fsync.
	if err := writeSuperblock(f.dbpath, wal.sb); err != nil {
		return fmt.Errorf("write superblock gen %d: %w", wal.sb.gen, err)
	}

	// Commit in-RAM metadata now that Step 4 superblock is durable on disk!
	f.committedGen = wal.sb.gen
	f.committedHash = bestHash
	f.tiles.tileDir = newTileDir
	f.tiles.hotSegID = hotSegID
	f.tiles.hotSegEnd = hotSegEnd
	f.tiles.coldSegID = coldSegID
	f.tiles.coldSegEnd = coldSegEnd

	// Update segStats from projectedStats (removing dead segments).
	f.tiles.segStats = make(map[segKey]*segStat, len(projectedStats))
	deadSet := make(map[segKey]struct{}, len(deadSegments))
	for _, dk := range deadSegments {
		deadSet[dk] = struct{}{}
	}
	for k, st := range projectedStats {
		if _, dead := deadSet[k]; dead {
			continue
		}
		stCopy := st
		f.tiles.segStats[k] = &stCopy
	}

	// Move recently flushed dirty multi-leaf tiles cleanly into Tail Nursery / Cold LRU
	// so post-flush reads stay hot in RAM with zero read cliff!
	f.tiles.cacheMu.Lock()
	for _, tid := range dirtyIDs {
		ct := f.tiles.dirty[tid]
		if len(ct.hashes) < 2 {
			continue // 0-leaf empty and 1-leaf inline don't need RAM cache slots
		}
		if tid >= hotThreshold {
			f.tiles.insertNurseryLocked(tid, ct)
		} else {
			f.tiles.insertColdLocked(tid, ct)
		}
	}
	f.tiles.cacheMu.Unlock()
	clear(f.tiles.dirty)
	f.tiles.dirtyBytes = 0
	clear(f.tiles.dirtyRow8)
	f.mid.commitFlushed(numFullTiles)

	// Commit in-RAM undo metadata.
	if uint64(len(f.undo.undoIdx)) < f.numBlocks {
		grown := make([]uint64, f.numBlocks)
		copy(grown, f.undo.undoIdx)
		f.undo.undoIdx = grown
	} else if uint64(len(f.undo.undoIdx)) > f.numBlocks {
		f.undo.undoIdx = f.undo.undoIdx[:f.numBlocks]
	}
	for i, e := range undoIdxDelta {
		f.undo.undoIdx[undoIdxFrom+uint64(i)] = e
	}
	f.undo.committedOnDisk = f.numBlocks
	f.undo.committedLive = f.numBlocks
	f.undo.prunedBefore = newPrunedBefore
	f.undo.activeSegID = undoSegID
	f.undo.activeSegEnd = undoSegEnd
	f.undo.resetPending()
	f.syncFlushPendingBytesLocked()

	if f.faultHook != nil {
		if err := f.faultHook("after_step4_superblock"); err != nil {
			return err
		}
	}

	// Step 5: Close handles to dead segments, truncate WAL, unlink dead & expired segments, syncDir!
	for _, dk := range deadSegments {
		_ = f.tiles.closeSegFile(dk)
	}
	for _, uid := range expiredUndoSegs {
		if uf, ok := f.undo.segFiles[uid]; ok {
			_ = uf.Close()
			delete(f.undo.segFiles, uid)
		}
		_ = os.Remove(undoSegPath(f.dbpath, uid))
	}
	if err := finishStep5Cleanup(f.dbpath, wal.sb, deadSegments, f.opts.undoDepth); err != nil {
		return fmt.Errorf("step 5 cleanup: %w", err)
	}
	return nil
}

func (f *Forest) closeHandlesOnly() error {
	f.pool.close()
	_ = f.mid.closeRow8File()
	err1 := f.tiles.closeAllFiles()
	err2 := f.undo.closeFiles()
	if err1 != nil {
		return err1
	}
	return err2
}

// Close flushes all pending state under bestHash, writes the fast-reload posindex.dat
// snapshot (tagged with bestHash + CRC32C), and closes all file handles and workers.
func (f *Forest) Close(bestHash [32]byte) error {
	f.mu.Lock()
	defer f.mu.Unlock()

	if f.dbpath != "" {
		if err := f.flushLocked(bestHash); err != nil {
			_ = f.closeHandlesOnly()
			return err
		}
		posPath := filepath.Join(f.dbpath, posIndexFileName)
		if err := f.posIdx.WriteSnapshot(posPath, f.committedGen, bestHash); err != nil {
			_ = f.closeHandlesOnly()
			return fmt.Errorf("write %s: %w", posIndexFileName, err)
		}
		if err := syncDir(f.dbpath); err != nil {
			_ = f.closeHandlesOnly()
			return err
		}
	}

	return f.closeHandlesOnly()
}
