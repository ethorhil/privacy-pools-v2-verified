# Edit one entry of a .wtns file: add DELTA (mod p) to witness entry INDEX. Used by the M5 harness
# to make a proof from a witness that violates the constraints (snarkjs groth16 prove does not check).
# usage: python3 -I match-wtns-edit.py in.wtns out.wtns INDEX DELTA
import struct, sys
src, dst, idx, delta = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
d = bytearray(open(src, 'rb').read())
assert d[:4] == b'wtns'
nsec = struct.unpack('<I', d[8:12])[0]
p = 12; secs = {}
for _ in range(nsec):
    t, l = struct.unpack('<IQ', d[p:p+12]); secs[t] = (p + 12, l); p += 12 + l
o, _ = secs[1]
n8 = struct.unpack('<I', d[o:o+4])[0]
q = int.from_bytes(d[o+4:o+4+n8], 'little')
nw = struct.unpack('<I', d[o+4+n8:o+8+n8])[0]
assert 0 < idx < nw
o, _ = secs[2]
a = o + idx * n8
v = (int.from_bytes(d[a:a+n8], 'little') + delta) % q
d[a:a+n8] = v.to_bytes(n8, 'little')
open(dst, 'wb').write(d)
print('wtns entry %d changed by +%d (of %d entries)' % (idx, delta, nw))
