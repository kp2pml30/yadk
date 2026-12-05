#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
bin=../../../tools/bin
mkdir -p build
python3 generate.py --spec >build/generated.mm0
python3 generate.py >build/generated.mm1
cmp fixture.mm0 build/generated.mm0
cmp fixture.mm1 build/generated.mm1
for th in 'x_fixtureElf: $ x_elf x_fixture $' 'x_fixtureLength: $ x_len x_fixture = Tb0 (ms (Tb0 (Tb0 x_elfF))) $' 'x_fixtureTail0: $ x_at x_fixture x_elf78 = x_elfF $' 'x_fixtureTail1: $ x_at x_fixture (ms x_elf78) = Tb1 u2 $'; do
  grep -Fqx "theorem $th;" fixture.mm0
done
grep -Fqx 'theorem x_fixtureSys: $ x_sysPrefix x_fixture x_entry $;' run.mm0
"$bin/mm0-rs" join run.mm0 build/fixture.flat.mm0
for mode in normal stripped; do
  flags=(); if [[ $mode == stripped ]]; then flags=(-s); fi
  "$bin/mm0-rs" compile -W "${flags[@]}" run.mm1 "build/$mode.mmb" >"build/$mode.log" 2>&1
  "$bin/mm0-c" "build/$mode.mmb" <build/fixture.flat.mm0
done
python3 - <<'PY'
from pathlib import Path
import re
flat = Path('build/fixture.flat.mm0').read_text()
basis = Path('../../R0.2b/basis/set.mm0').read_text()
axioms = lambda s: re.findall(r'^axiom\s+([^;]+;)', s, re.M)
assert len(axioms(flat)) == 23 and axioms(flat) == axioms(basis)
original = 'x_at x_fixture (ms x_elf78) = Tb1 u2'
assert flat.count(original) == 1
Path('build/wrong-tail.mm0').write_text(flat.replace(original, original.replace('Tb1 u2', 'Tb0 u2')))
PY
rc=0; "$bin/mm0-c" build/stripped.mmb <build/wrong-tail.mm0 >build/wrong-tail.log 2>&1 || rc=$?
[[ $rc == 255 ]] || { echo "Wrong-tail checker status: $rc"; exit 1; }
printf '%s\n' 'Closed 122-byte fixture: normal and stripped verified; wrong tail rejected'
