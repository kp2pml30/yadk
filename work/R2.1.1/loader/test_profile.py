"""Evaluate the public field-reader equations on an independently packed ELF64 fixture."""
import re
import struct
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit('field tests require Python assertions')
if len(sys.argv) > 2:
    raise SystemExit('usage: test_profile.py [loader.mm0]')
spec = (Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name('loader.mm0')).read_text()
defs = {n: (args.split() if args else [], text) for n, args, text in re.findall(
    r'\bdef (\w+)(?: \(([A-Z ]+):class\))?: (?:class|wff) = \$(.*?)\$;', re.sub(r'--[^\n]*', '', spec), re.S)}
ops = {'mz': (0, lambda: 0), 'pAdd': (2, int.__add__), 'pMul': (2, int.__mul__),
       'ms': (1, lambda x: x+1), 'Tb0': (1, lambda x: 2*x), 'Tb1': (1, lambda x: 2*x+1),
       'paLT': (2, int.__lt__), 'x_addr': (1, lambda i: 0x400000+i),
       'x_at': (2, lambda m,i: m[i] if i < len(m) else 0), 'x_len': (1, len),
       'x_seq': (1, lambda m: isinstance(m, bytes))}

def evaluate(name, *values):
    names, body = defs[name]
    env = dict(zip(names, values, strict=True))
    tokens = iter(re.findall(r'\w+|/\\|\\/|\S', body))
    def atom(t):
        if t == '(':
            return expr(next(tokens), ')')
        if t in env:
            return env[t]
        if re.fullmatch(r'u[0-9a-f]+', t):
            return int(t[1:], 16)
        if t in ops:
            n, f = ops[t]
        else:
            n, f = len(defs[t][0]), lambda *args: evaluate(t, *args)
        return f(*[atom(next(tokens)) for _ in range(n)])
    def expr(t, stop):
        x = atom(t)
        op = next(tokens, None)
        if op == '=':
            x = x == atom(next(tokens)); op = next(tokens, None)
        if op in ('/\\', '\\/'):
            y = expr(next(tokens), stop)
            return (x and y) if op == '/\\' else (x or y)
        assert op == stop, (name, op, stop)
        return x
    return expr(next(tokens), None)

def fixture(payload):
    n = 120 + len(payload)
    return (struct.pack('<16sHHIQQQIHHHHHH', b'\x7fELF\x02\x01\x01', 2, 62, 1,
                        0x400078, 64, 0, 0, 64, 56, 1, 0, 0, 0)
            + struct.pack('<IIQQQQQQ', 1, 5, 0, 0x400000, 0x400000, n, n, 4096) + payload)

for payload in (b'A', bytes(range(256))*3):
    image = fixture(payload)
    assert evaluate('x_elf', image), 'rejects a canonical ELF64'
    for i in range(120):
        changed = bytearray(image); changed[i] ^= 1
        assert not evaluate('x_elf', bytes(changed)), f'accepts altered header byte {i}'
assert not evaluate('x_elf', fixture(b'')), 'entry past file'
print('ELF64 field tests OK')
