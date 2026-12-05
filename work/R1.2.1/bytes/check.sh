#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
b=$(mktemp -d "$PWD/check.XXXXXX")
printf 'Replay artifacts: %s\n' "$b"
rs=../../../tools/bin/mm0-rs
c=../../../tools/bin/mm0-c
"$rs" join boundary.mm0 "$b/sequence.flat.mm0"
for mode in normal stripped; do
  opts=(); [[ $mode == normal ]] || opts+=(-s)
  "$rs" compile -W "${opts[@]}" boundary.mm1 "$b/$mode.mmb" >"$b/$mode.log" 2>&1
  "$c" "$b/$mode.mmb" <"$b/sequence.flat.mm0"
done
python3 - "$b" <<'PY'
import re, sys
from pathlib import Path
out = Path(sys.argv[1]); flat = (out/'sequence.flat.mm0').read_text()
basis = Path('../../R0.2b/basis/set.mm0').read_text()
def primitives(src):
    return re.findall(r'(?ms)^(?:axiom |term |[^\n;]*\bsort )[^;]*;', src)
assert primitives(flat) == primitives(basis)
assert len(re.findall('^axiom ', flat, re.M)) == 23
assert not re.search(r'\b(?:sorry|ax_ac)\b', flat)
old = 'bytes_seq (bytes_cat A N B) (pAdd N M)'; new = 'bytes_seq (bytes_cat A N B) N'
assert flat.count(old) == 1
(out/'wrong-length.mm0').write_text(flat.replace(old, new))
PY
rc=0; "$c" "$b/stripped.mmb" <"$b/wrong-length.mm0" >"$b/negative.log" 2>&1 || rc=$?
[[ $rc == 255 ]] || { echo "unexpected altered-length verifier status $rc" >&2; exit 1; }
echo OK
