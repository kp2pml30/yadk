#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
bin=../../../tools/bin
mkdir -p build
out=$(mktemp -d build/replay.XXXXXX)
python3 test_profile.py
"$bin/mm0-rs" join loader.mm0 "$out/loader.flat.mm0"
for mode in normal stripped; do
  flags=(); if [[ $mode == stripped ]]; then flags=(-s); fi
  "$bin/mm0-rs" compile -W "${flags[@]}" loader.mm1 "$out/$mode.mmb" > "$out/$mode.log" 2>&1 || { printf 'Compile failed: %s\n' "$out/$mode.log"; exit 1; }
  "$bin/mm0-c" "$out/$mode.mmb" < "$out/loader.flat.mm0"
done
python3 - "$out" <<'PY'
from pathlib import Path
import re, sys
out = Path(sys.argv[1]); original = (out/'loader.flat.mm0').read_text()
basis = Path('../../R0.2b/basis/set.mm0').read_text()
axioms = lambda text: re.findall(r'^axiom\s+([^;]+;)', text, re.M)
assert len(axioms(original)) == 23 and axioms(original) == axioms(basis)
assert not re.search(r'\b(?:ax_ac|sorry)\b', original)
old = 'paLT (x_len M) (x_elfFilesz M) -> ~ x_elf M'
assert original.count(old) == 1
(out/'altered.mm0').write_text(original.replace(old, old.replace(' -> ~ ', ' -> ')))
PY
rc=0; "$bin/mm0-c" "$out/stripped.mmb" < "$out/altered.mm0" > "$out/altered.log" 2>&1 || rc=$?
[[ $rc == 255 ]] || { printf 'Unexpected altered-statement exit %s\n' "$rc"; exit 1; }
printf 'Altered extent theorem rejected; evidence: %s\nOK\n' "$out"
