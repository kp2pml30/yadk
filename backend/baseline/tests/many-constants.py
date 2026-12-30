# Records of rank 2 with more constants, small integers that nothing uses, and the output TO in the header
# Usage: many-constants.py IN COUNT TO OUT
import struct
import sys
from pathlib import Path

source, count, to, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
words = [w for (w,) in struct.iter_unpack('<Q', Path(source).read_bytes())]
made = words[:3] + [to] + words[4:8]
constants = 0
at = 8
while at < len(words):
	end = at + 8 + words[at + 2]
	record = words[at:end]
	at = end
	if record[0] == 83:
		constants = record[7]
		record[7] += count
	if record[0] == 89:
		for i in range(count):
			made += [86, 0, 0, 0, 0, constants + 1 + i, 0, 2 * i]
	made += record
Path(out).write_bytes(struct.pack(f'<{len(made)}Q', *made))
