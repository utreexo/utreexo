package forest

import (
	"bufio"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sync"

	"github.com/utreexo/utreexo"
)

const (
	// Wire tags in top 2 bits of blkAndKind in stripe_<s>.ev.
	wireEvAdd       uint32 = 0 // 40 bytes: relLeaf(4) | blkAndKind(4) | hash(32)
	wireEvDel       uint32 = 1 // 16 bytes: relLeaf(4) | blkAndKind(4) | opIdx(4) | check32(4)
	wireEvTailTouch uint32 = 2 // 8 bytes:  relLeaf(4) | blkAndKind(4)

	wireBlkMask uint32 = (1 << 30) - 1

	stripeWriteBufSize = 256 << 10 // 256 KiB sequential writer per stripe
	maxOpenStripeFDs   = 32

	fragWriteBufSize = 256 << 10 // 256 KiB buffered writer per block bucket
	fragKindDirect   = uint8(0)
	fragKindChunkRel = uint8(1)

	undoSpillMemLimit = 64 << 20 // spill pending undo records past 64 MiB
)

// Internal Pass-2 sort order: bulkEvDel < bulkEvAdd < bulkEvTailTouch.
const (
	bulkEvDel       uint8 = 0
	bulkEvAdd       uint8 = 1
	bulkEvTailTouch uint8 = 2
)

// delSum256 is an order-independent 256-bit multiset checksum (4 × uint64
// limbs modulo 2^64) verifying that every evDel applied in Pass 2 matched the
// exact 32-byte hash resolved in Pass 1.
type delSum256 [4]uint64

func (d *delSum256) addHash(h utreexo.Hash) {
	d[0] += binary.LittleEndian.Uint64(h[0:8])
	d[1] += binary.LittleEndian.Uint64(h[8:16])
	d[2] += binary.LittleEndian.Uint64(h[16:24])
	d[3] += binary.LittleEndian.Uint64(h[24:32])
}

func (d *delSum256) add(other delSum256) {
	d[0] += other[0]
	d[1] += other[1]
	d[2] += other[2]
	d[3] += other[3]
}

// stripeLayout maps every chunkID (and leafPos) monotonically into contiguous
// chunk-aligned stripes so Pass 2 processes chunks in strictly ascending order
// while keeping each stripe's Pass-2 sort memory bounded even at Mainnet scale.
type stripeLayout struct {
	histEndChunk        uint64 // chunks < histEndChunk are in the historical zone
	histStripes         int    // number of historical stripes (0 if histEndChunk == 0)
	histChunksPerStripe uint64
	growthChunksPer     uint64 // <= 64 chunks (<= 4.19M leaves) per growth stripe
}

func makeStripeLayout(initNumLeaves uint64, numStripes int, expectedNewLeaves uint64) stripeLayout {
	if numStripes < 1 {
		numStripes = 1
	}
	if numStripes > 64 {
		numStripes = 64
	}

	histEnd := initNumLeaves >> chunkRows
	var histStripes int
	var histPer uint64
	growthBudget := numStripes

	if histEnd > 0 {
		histStripes = numStripes / 2
		if histStripes < 1 {
			histStripes = 1
		}
		if uint64(histStripes) > histEnd {
			histStripes = int(histEnd)
		}
		histPer = (histEnd + uint64(histStripes) - 1) / uint64(histStripes)
		if histPer > 32768 {
			histPer = 32768
			histStripes = int((histEnd + histPer - 1) / histPer)
		}
		growthBudget = numStripes - histStripes
		if growthBudget < 1 {
			growthBudget = 1
		}
	}

	// Size growth stripes to keep each stripe <= 64 chunks (~4.19M leaves = ~168 MiB evAdd).
	estNewChunks := uint64(1024)
	if expectedNewLeaves > 0 {
		estNewChunks = (expectedNewLeaves >> chunkRows) + 1
	}
	growthPer := (estNewChunks + uint64(growthBudget) - 1) / uint64(growthBudget)
	if growthPer < 1 {
		growthPer = 1
	}
	if growthPer > 64 {
		growthPer = 64
	}

	return stripeLayout{
		histEndChunk:        histEnd,
		histStripes:         histStripes,
		histChunksPerStripe: histPer,
		growthChunksPer:     growthPer,
	}
}

func (l stripeLayout) stripeOfChunk(chunkID uint64) (stripeIdx int, startChunk, endChunk uint64) {
	if chunkID < l.histEndChunk {
		s := int(chunkID / l.histChunksPerStripe)
		sc := uint64(s) * l.histChunksPerStripe
		ec := sc + l.histChunksPerStripe
		if ec > l.histEndChunk {
			ec = l.histEndChunk
		}
		return s, sc, ec
	}
	rel := chunkID - l.histEndChunk
	g := int(rel / l.growthChunksPer)
	sc := l.histEndChunk + uint64(g)*l.growthChunksPer
	ec := sc + l.growthChunksPer
	return l.histStripes + g, sc, ec
}

func (l stripeLayout) chunkRangeOfStripe(stripeIdx int) (startChunk, endChunk uint64) {
	if stripeIdx < l.histStripes {
		sc := uint64(stripeIdx) * l.histChunksPerStripe
		ec := sc + l.histChunksPerStripe
		if ec > l.histEndChunk {
			ec = l.histEndChunk
		}
		return sc, ec
	}
	g := uint64(stripeIdx - l.histStripes)
	sc := l.histEndChunk + g*l.growthChunksPer
	return sc, sc + l.growthChunksPer
}

// stripeWriter manages append-only sequential writes to stripe_<s>.ev with a
// bounded open-FD pool so even very large windows stay within <= 32 open FDs.
type stripeWriter struct {
	idx        int
	path       string
	startChunk uint64
	endChunk   uint64
	baseLeaf   uint64

	f       *os.File
	buf     []byte
	written int64
	events  int
	adds    int
	delSum  delSum256
	lastUse uint64
}

type stripeWriterPool struct {
	dir      string
	layout   stripeLayout
	stripes  []*stripeWriter
	openList []*stripeWriter
	useClock uint64
	mu       sync.Mutex // guards collision readback flushes against concurrent access
}

func newStripeWriterPool(dir string, layout stripeLayout) *stripeWriterPool {
	return &stripeWriterPool{
		dir:    dir,
		layout: layout,
	}
}

func (p *stripeWriterPool) getStripe(chunkID uint64) (*stripeWriter, error) {
	sIdx, sc, ec := p.layout.stripeOfChunk(chunkID)
	if sIdx >= len(p.stripes) {
		grown := make([]*stripeWriter, sIdx+1)
		copy(grown, p.stripes)
		p.stripes = grown
	}
	sw := p.stripes[sIdx]
	if sw == nil {
		sw = &stripeWriter{
			idx:        sIdx,
			path:       filepath.Join(p.dir, fmt.Sprintf("stripe_%04d.ev", sIdx)),
			startChunk: sc,
			endChunk:   ec,
			baseLeaf:   sc << chunkRows,
		}
		p.stripes[sIdx] = sw
	}
	p.useClock++
	sw.lastUse = p.useClock
	if sw.f == nil {
		if err := p.openStripeFile(sw); err != nil {
			return nil, err
		}
	}
	return sw, nil
}

func (p *stripeWriterPool) openStripeFile(sw *stripeWriter) error {
	if len(p.openList) >= maxOpenStripeFDs {
		// Evict least-recently-used open stripe writer.
		lruIdx := 0
		for i := 1; i < len(p.openList); i++ {
			if p.openList[i].lastUse < p.openList[lruIdx].lastUse {
				lruIdx = i
			}
		}
		victim := p.openList[lruIdx]
		if err := flushAndCloseStripe(victim); err != nil {
			return err
		}
		p.openList[lruIdx] = p.openList[len(p.openList)-1]
		p.openList = p.openList[:len(p.openList)-1]
	}

	flags := os.O_CREATE | os.O_RDWR | os.O_APPEND
	f, err := os.OpenFile(sw.path, flags, 0o600)
	if err != nil {
		return err
	}
	sw.f = f
	if sw.buf == nil {
		sw.buf = make([]byte, 0, stripeWriteBufSize)
	}
	p.openList = append(p.openList, sw)
	return nil
}

func flushStripeBuf(sw *stripeWriter) error {
	if len(sw.buf) == 0 || sw.f == nil {
		return nil
	}
	if _, err := sw.f.Write(sw.buf); err != nil {
		return err
	}
	sw.written += int64(len(sw.buf))
	sw.buf = sw.buf[:0]
	return nil
}

func flushAndCloseStripe(sw *stripeWriter) error {
	if sw.f == nil {
		return nil
	}
	err1 := flushStripeBuf(sw)
	err2 := sw.f.Close()
	sw.f = nil
	sw.buf = nil
	if err1 != nil {
		return err1
	}
	return err2
}

// appendRaw appends a pre-encoded batch of wire events into this stripe writer.
func (sw *stripeWriter) appendRaw(data []byte, events, adds int, delSum delSum256) error {
	if len(data) == 0 {
		return nil
	}
	if len(sw.buf) > 0 && len(sw.buf)+len(data) > cap(sw.buf) {
		if err := flushStripeBuf(sw); err != nil {
			return err
		}
	}
	if len(data) >= cap(sw.buf) {
		if _, err := sw.f.Write(data); err != nil {
			return err
		}
		sw.written += int64(len(data))
	} else {
		sw.buf = append(sw.buf, data...)
	}
	sw.events += events
	sw.adds += adds
	sw.delSum.add(delSum)
	return nil
}

func appendWireAdd(dst []byte, relLeaf, relBlk uint32, h utreexo.Hash) []byte {
	off := len(dst)
	if cap(dst)-off < 40 {
		newCap := cap(dst) * 2
		if newCap < off+40 {
			newCap = off + 4096
		}
		grown := make([]byte, off, newCap)
		copy(grown, dst)
		dst = grown
	}
	dst = dst[:off+40]
	binary.LittleEndian.PutUint32(dst[off:off+4], relLeaf)
	binary.LittleEndian.PutUint32(dst[off+4:off+8], (wireEvAdd<<30)|(relBlk&wireBlkMask))
	copy(dst[off+8:off+40], h[:])
	return dst
}

func appendWireDel(dst []byte, relLeaf, relBlk, opIdx uint32, h utreexo.Hash) []byte {
	off := len(dst)
	if cap(dst)-off < 16 {
		newCap := cap(dst) * 2
		if newCap < off+16 {
			newCap = off + 4096
		}
		grown := make([]byte, off, newCap)
		copy(grown, dst)
		dst = grown
	}
	dst = dst[:off+16]
	binary.LittleEndian.PutUint32(dst[off:off+4], relLeaf)
	binary.LittleEndian.PutUint32(dst[off+4:off+8], (wireEvDel<<30)|(relBlk&wireBlkMask))
	binary.LittleEndian.PutUint32(dst[off+8:off+12], opIdx)
	copy(dst[off+12:off+16], h[9:13])
	return dst
}

func appendWireTailTouch(dst []byte, relLeaf, relBlk uint32) []byte {
	off := len(dst)
	if cap(dst)-off < 8 {
		newCap := cap(dst) * 2
		if newCap < off+8 {
			newCap = off + 4096
		}
		grown := make([]byte, off, newCap)
		copy(grown, dst)
		dst = grown
	}
	dst = dst[:off+8]
	binary.LittleEndian.PutUint32(dst[off:off+4], relLeaf)
	binary.LittleEndian.PutUint32(dst[off+4:off+8], (wireEvTailTouch<<30)|(relBlk&wireBlkMask))
	return dst
}

func (p *stripeWriterPool) sealAll() ([]sealedStripe, error) {
	p.mu.Lock()
	defer p.mu.Unlock()
	for _, sw := range p.openList {
		if err := flushAndCloseStripe(sw); err != nil {
			return nil, err
		}
	}
	p.openList = nil

	out := make([]sealedStripe, len(p.stripes))
	for i, sw := range p.stripes {
		if sw == nil || sw.events == 0 {
			sc, ec := p.layout.chunkRangeOfStripe(i)
			out[i] = sealedStripe{
				idx:        i,
				startChunk: sc,
				endChunk:   ec,
				baseLeaf:   sc << chunkRows,
			}
			continue
		}
		out[i] = sealedStripe{
			idx:        sw.idx,
			path:       sw.path,
			startChunk: sw.startChunk,
			endChunk:   sw.endChunk,
			baseLeaf:   sw.baseLeaf,
			events:     sw.events,
			adds:       sw.adds,
			delSum:     sw.delSum,
		}
	}
	return out, nil
}

func (p *stripeWriterPool) closeAll() error {
	p.mu.Lock()
	defer p.mu.Unlock()
	var firstErr error
	for _, sw := range p.openList {
		if err := flushAndCloseStripe(sw); err != nil && firstErr == nil {
			firstErr = err
		}
	}
	p.openList = nil
	return firstErr
}

// lookupAddedLeaf scans the stripe owning leafPos for a rare 72-bit posIdx tag
// collision against a leaf added earlier in the same Pass-1 session.
func (p *stripeWriterPool) lookupAddedLeaf(leafPos uint64) (utreexo.Hash, bool, error) {
	p.mu.Lock()
	defer p.mu.Unlock()

	sIdx, _, _ := p.layout.stripeOfChunk(leafPos >> chunkRows)
	if sIdx >= len(p.stripes) || p.stripes[sIdx] == nil {
		return emptyHash, false, nil
	}
	sw := p.stripes[sIdx]
	if err := flushStripeBuf(sw); err != nil {
		return emptyHash, false, err
	}
	return scanStripeForLeafAdd(sw.path, uint32(leafPos-sw.baseLeaf))
}

func scanStripeForLeafAdd(path string, targetRelLeaf uint32) (utreexo.Hash, bool, error) {
	f, err := os.Open(path)
	if err != nil {
		if os.IsNotExist(err) {
			return emptyHash, false, nil
		}
		return emptyHash, false, err
	}
	defer func() { _ = f.Close() }()

	br := bufio.NewReaderSize(f, 1<<20)
	var hdr [8]byte
	var addBuf [32]byte
	var delBuf [8]byte
	var found utreexo.Hash
	has := false

	for {
		if _, err := io.ReadFull(br, hdr[:]); err != nil {
			if errors.Is(err, io.EOF) {
				return found, has, nil
			}
			return emptyHash, false, err
		}
		relLeaf := binary.LittleEndian.Uint32(hdr[0:4])
		kind := binary.LittleEndian.Uint32(hdr[4:8]) >> 30
		switch kind {
		case wireEvAdd:
			if _, err := io.ReadFull(br, addBuf[:]); err != nil {
				return emptyHash, false, err
			}
			if relLeaf == targetRelLeaf {
				found = addBuf
				has = true
			}
		case wireEvDel:
			if _, err := io.ReadFull(br, delBuf[:]); err != nil {
				return emptyHash, false, err
			}
		case wireEvTailTouch:
			// no payload
		default:
			return emptyHash, false, fmt.Errorf("corrupt stripe event kind %d", kind)
		}
	}
}

type sealedStripe struct {
	idx        int
	path       string
	startChunk uint64
	endChunk   uint64
	baseLeaf   uint64
	events     int
	adds       int
	delSum     delSum256
}

// bulkStripeEvent is a compact 16-byte decoded event for ultra-fast Pass-2
// sorting and scanning (4 events per 64B cache line).
//
// key packs the complete 64-bit unsigned lexicographic sort tuple:
//   - bits 40..63 (24 bits): relTileID = relLeaf >> 8
//   - bits 10..39 (30 bits): relBlk    (< 2^30)
//   - bits  8..9  ( 2 bits): kind      (bulkEvDel=0 < bulkEvAdd=1 < bulkEvTailTouch=2)
//   - bits  0..7  ( 8 bits): localLeaf = relLeaf & 255
type bulkStripeEvent struct {
	key  uint64
	arg0 uint32 // bulkEvAdd: index into addHashes; bulkEvDel: opIdx
	arg1 uint32 // bulkEvDel: check32
}

func packBulkEventKey(relLeaf, blk uint32, kind uint8) uint64 {
	return (uint64(relLeaf>>tileRows) << 40) |
		(uint64(blk&wireBlkMask) << 10) |
		(uint64(kind&3) << 8) |
		uint64(relLeaf&(tileLeaves-1))
}

func (e bulkStripeEvent) relTile() uint32  { return uint32(e.key >> 40) }
func (e bulkStripeEvent) blk() uint32      { return uint32((e.key >> 10) & uint64(wireBlkMask)) }
func (e bulkStripeEvent) kind() uint8      { return uint8((e.key >> 8) & 3) }
func (e bulkStripeEvent) localLeaf() uint8 { return uint8(e.key) }

func readSealedStripe(st sealedStripe) ([]bulkStripeEvent, []utreexo.Hash, error) {
	if st.events == 0 || st.path == "" {
		return nil, nil, nil
	}
	raw, err := os.ReadFile(st.path)
	if err != nil {
		return nil, nil, err
	}

	events := make([]bulkStripeEvent, 0, st.events)
	addHashes := make([]utreexo.Hash, 0, st.adds)

	n := len(raw)
	for off := 0; off < n; {
		if off+8 > n {
			return nil, nil, fmt.Errorf("stripe %d truncated header at offset %d", st.idx, off)
		}
		relLeaf := binary.LittleEndian.Uint32(raw[off : off+4])
		blkAndKind := binary.LittleEndian.Uint32(raw[off+4 : off+8])
		blk := blkAndKind & wireBlkMask
		wKind := blkAndKind >> 30
		off += 8

		switch wKind {
		case wireEvAdd:
			if off+32 > n {
				return nil, nil, fmt.Errorf("stripe %d truncated add payload at offset %d", st.idx, off)
			}
			hIdx := uint32(len(addHashes))
			addHashes = append(addHashes, *(*utreexo.Hash)(raw[off : off+32]))
			events = append(events, bulkStripeEvent{
				key:  packBulkEventKey(relLeaf, blk, bulkEvAdd),
				arg0: hIdx,
			})
			off += 32
		case wireEvDel:
			if off+8 > n {
				return nil, nil, fmt.Errorf("stripe %d truncated del payload at offset %d", st.idx, off)
			}
			events = append(events, bulkStripeEvent{
				key:  packBulkEventKey(relLeaf, blk, bulkEvDel),
				arg0: binary.LittleEndian.Uint32(raw[off : off+4]),
				arg1: binary.LittleEndian.Uint32(raw[off+4 : off+8]),
			})
			off += 8
		case wireEvTailTouch:
			events = append(events, bulkStripeEvent{
				key: packBulkEventKey(relLeaf, blk, bulkEvTailTouch),
			})
		default:
			return nil, nil, fmt.Errorf("corrupt stripe %d event kind %d", st.idx, wKind)
		}
	}
	return events, addHashes, nil
}

// fragBucketWriter is a per-block-bucket append-only fragment file
// (blk_<k>.frag) shared by Pass-2 chunk workers and consumed once by Pass 3.
type fragBucketWriter struct {
	mu     sync.Mutex
	path   string
	f      *os.File
	buf    []byte
	closed bool
	hasAny bool
}

func newFragBucketWriter(path string) *fragBucketWriter {
	return &fragBucketWriter{path: path}
}

func (b *fragBucketWriter) appendBytes(data []byte) error {
	if len(data) == 0 {
		return nil
	}
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.closed {
		return fmt.Errorf("frag bucket %s already closed", b.path)
	}
	b.hasAny = true
	if b.f == nil {
		f, err := os.OpenFile(b.path, os.O_CREATE|os.O_RDWR|os.O_TRUNC, 0o600)
		if err != nil {
			return err
		}
		b.f = f
		b.buf = make([]byte, 0, fragWriteBufSize)
	}
	if len(b.buf) > 0 && len(b.buf)+len(data) > cap(b.buf) {
		if _, err := b.f.Write(b.buf); err != nil {
			return err
		}
		b.buf = b.buf[:0]
	}
	if len(data) >= cap(b.buf) {
		_, err := b.f.Write(data)
		return err
	}
	b.buf = append(b.buf, data...)
	return nil
}

func (b *fragBucketWriter) seal() (bool, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.closed {
		return b.hasAny, nil
	}
	b.closed = true
	if b.f == nil {
		return false, nil
	}
	var err1 error
	if len(b.buf) > 0 {
		_, err1 = b.f.Write(b.buf)
		b.buf = nil
	}
	err2 := b.f.Close()
	b.f = nil
	if err1 != nil {
		return b.hasAny, err1
	}
	return b.hasAny, err2
}

// Direct Kind-0 record encoding:
// [kind=0:1B | relBlkInBucket:2B | nTargs:4B | nFrags:4B]
// + nTargs * [callerIdx:4B | pos63:8B]
// + nFrags * [pos63:8B | hash:32B]
type bulkDirectTarg struct {
	callerIdx uint32
	pos63     uint64
}

func appendDirectFragRecord(dst []byte, relBlkInBucket uint16, targs []bulkDirectTarg, frags []proofFragment) []byte {
	if len(targs) == 0 && len(frags) == 0 {
		return dst
	}
	need := 11 + len(targs)*12 + len(frags)*40
	if cap(dst)-len(dst) < need {
		newCap := cap(dst) * 2
		if newCap < len(dst)+need {
			newCap = len(dst) + need + 4096
		}
		grown := make([]byte, len(dst), newCap)
		copy(grown, dst)
		dst = grown
	}
	off := len(dst)
	dst = dst[:off+need]
	dst[off] = fragKindDirect
	binary.LittleEndian.PutUint16(dst[off+1:off+3], relBlkInBucket)
	binary.LittleEndian.PutUint32(dst[off+3:off+7], uint32(len(targs)))
	binary.LittleEndian.PutUint32(dst[off+7:off+11], uint32(len(frags)))
	off += 11
	for _, t := range targs {
		binary.LittleEndian.PutUint32(dst[off:off+4], t.callerIdx)
		binary.LittleEndian.PutUint64(dst[off+4:off+12], t.pos63)
		off += 12
	}
	for _, f := range frags {
		binary.LittleEndian.PutUint64(dst[off:off+8], f.pos)
		copy(dst[off+8:off+40], f.hash[:])
		off += 40
	}
	return dst
}

// Chunk-relative Kind-1 record encoding:
// [kind=1:1B | relBlkInBucket:2B | chunkID:4B | nTargs:4B | nFrags:4B]
// + nTargs * [callerIdx:4B | relDepth:1B | relBits:2B]
// + nFrags * [relDepth:1B | relBits:2B | hash:32B]
type bulkChunkRelTarg struct {
	callerIdx uint32
	relDepth  uint8
	relBits   uint16
}

type bulkChunkRelFrag struct {
	relDepth uint8
	relBits  uint16
	hash     utreexo.Hash
}

func appendChunkRelFragRecord(dst []byte, relBlkInBucket uint16, chunkID uint32,
	targs []bulkChunkRelTarg, frags []bulkChunkRelFrag) []byte {

	if len(targs) == 0 && len(frags) == 0 {
		return dst
	}
	need := 15 + len(targs)*7 + len(frags)*35
	if cap(dst)-len(dst) < need {
		newCap := cap(dst) * 2
		if newCap < len(dst)+need {
			newCap = len(dst) + need + 4096
		}
		grown := make([]byte, len(dst), newCap)
		copy(grown, dst)
		dst = grown
	}
	off := len(dst)
	dst = dst[:off+need]
	dst[off] = fragKindChunkRel
	binary.LittleEndian.PutUint16(dst[off+1:off+3], relBlkInBucket)
	binary.LittleEndian.PutUint32(dst[off+3:off+7], chunkID)
	binary.LittleEndian.PutUint32(dst[off+7:off+11], uint32(len(targs)))
	binary.LittleEndian.PutUint32(dst[off+11:off+15], uint32(len(frags)))
	off += 15
	for _, t := range targs {
		binary.LittleEndian.PutUint32(dst[off:off+4], t.callerIdx)
		dst[off+4] = t.relDepth
		binary.LittleEndian.PutUint16(dst[off+5:off+7], t.relBits)
		off += 7
	}
	for _, f := range frags {
		dst[off] = f.relDepth
		binary.LittleEndian.PutUint16(dst[off+1:off+3], f.relBits)
		copy(dst[off+3:off+35], f.hash[:])
		off += 35
	}
	return dst
}

// undoSpillBuf holds encoded per-block undo records for a BulkSession in RAM
// while total bytes <= undoSpillMemLimit, spilling seamlessly to a temp file
// inside ScratchDir when a huge window exceeds 64 MiB.
type undoSpillBuf struct {
	path      string
	inRAM     [][]byte
	ramBytes  int64
	spilled   bool
	file      *os.File
	bw        *bufio.Writer
	numBlocks int
}

func newUndoSpillBuf(dir string) *undoSpillBuf {
	return &undoSpillBuf{
		path: filepath.Join(dir, "undo_pending.tmp"),
	}
}

func (u *undoSpillBuf) appendRecords(recs [][]byte) error {
	for _, rec := range recs {
		u.numBlocks++
		if !u.spilled && u.ramBytes+int64(len(rec)+16) <= undoSpillMemLimit {
			u.inRAM = append(u.inRAM, rec)
			u.ramBytes += int64(len(rec) + 16)
			continue
		}
		if !u.spilled {
			if err := u.startSpill(); err != nil {
				return err
			}
		}
		if err := u.writeOne(rec); err != nil {
			return err
		}
	}
	return nil
}

func (u *undoSpillBuf) startSpill() error {
	f, err := os.OpenFile(u.path, os.O_CREATE|os.O_RDWR|os.O_TRUNC, 0o600)
	if err != nil {
		return err
	}
	u.file = f
	u.bw = bufio.NewWriterSize(f, 1<<20)
	u.spilled = true
	for _, rec := range u.inRAM {
		if err := u.writeOne(rec); err != nil {
			return err
		}
	}
	u.inRAM = nil
	u.ramBytes = 0
	return nil
}

func (u *undoSpillBuf) writeOne(rec []byte) error {
	var lenBuf [4]byte
	binary.LittleEndian.PutUint32(lenBuf[:], uint32(len(rec)))
	if _, err := u.bw.Write(lenBuf[:]); err != nil {
		return err
	}
	_, err := u.bw.Write(rec)
	return err
}

func (u *undoSpillBuf) seal() error {
	if !u.spilled || u.file == nil {
		return nil
	}
	if err := u.bw.Flush(); err != nil {
		return err
	}
	err := u.file.Close()
	u.file = nil
	u.bw = nil
	return err
}

// commitInto appends all buffered/spilled undo records into dst in block order.
func (u *undoSpillBuf) commitInto(dst *undoLog) error {
	if !u.spilled {
		for _, rec := range u.inRAM {
			dst.pending = append(dst.pending, rec)
			dst.pendingBytes += int64(len(rec) + 16)
		}
		u.inRAM = nil
		u.ramBytes = 0
		return nil
	}

	f, err := os.Open(u.path)
	if err != nil {
		return err
	}
	defer func() {
		_ = f.Close()
		_ = os.Remove(u.path)
	}()

	br := bufio.NewReaderSize(f, 1<<20)
	var lenBuf [4]byte
	for i := 0; i < u.numBlocks; i++ {
		if _, err := io.ReadFull(br, lenBuf[:]); err != nil {
			return fmt.Errorf("read spilled undo record %d len: %w", i, err)
		}
		n := binary.LittleEndian.Uint32(lenBuf[:])
		rec := make([]byte, n)
		if _, err := io.ReadFull(br, rec); err != nil {
			return fmt.Errorf("read spilled undo record %d payload: %w", i, err)
		}
		dst.pending = append(dst.pending, rec)
		dst.pendingBytes += int64(len(rec) + 16)
	}
	return nil
}

func (u *undoSpillBuf) close() {
	if u.file != nil {
		_ = u.file.Close()
		u.file = nil
		u.bw = nil
	}
	u.inRAM = nil
	u.ramBytes = 0
}
