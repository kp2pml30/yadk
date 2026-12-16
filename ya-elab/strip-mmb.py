"""
strip-mmb.py IN.mmb OUT.mmb: IN without its index, as --strip and `mm0-rs compile -s` write it:
its bytes up to the end of the proof stream, p_index 0, then 4 zero bytes"""

import sys
from pathlib import Path

P_PROOF = 24
P_INDEX = 32
HEADER = 40


def strip(mmb):
	if mmb[:5] != b'MM0B\x01' or not any(mmb[P_INDEX:HEADER]):
		raise ValueError('not an MMB with an index')
	pos = int.from_bytes(mmb[P_PROOF : P_PROOF + 4], 'little')
	# each statement's command has the statement's length as its data; command 0 ends the stream
	while mmb[pos]:
		width = (0, 1, 2, 4)[mmb[pos] >> 6]
		size = int.from_bytes(mmb[pos + 1 : pos + 1 + width], 'little')
		if size <= width:
			raise ValueError(f'byte {pos}: a statement of length {size}')
		pos += size
	return mmb[:P_INDEX] + bytes(HEADER - P_INDEX) + mmb[HEADER : pos + 1] + bytes(4)


if __name__ == '__main__':
	Path(sys.argv[2]).write_bytes(strip(Path(sys.argv[1]).read_bytes()))
