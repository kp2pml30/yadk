#!/usr/bin/env bash
# Replay: lib provenance, strict compile, interface regeneration, independent C check, negative controls
set -euo pipefail
cd "$(dirname "$0")"
T=../../tools/bin
S=../R0.2b
mkdir -p build
cmp lib/basis/set.mm0 $S/basis/set.mm0 && cmp lib/library/logic.mm1 $S/library/logic.mm1
for m in core bridge word ops mem slots int sum; do python3 mkmm0.py yair/$m.mm1 yair/$m.mm0; done
$T/mm0-rs compile -W yair/sum.mm1 build/sum.mmb
$T/mm0-rs compile -W -s yair/sum.mm1 build/sum.s.mmb
$T/mm0-rs join yair/sum.mm0 build/sum.flat.mm0
$T/mm0-c build/sum.mmb < build/sum.flat.mm0
$T/mm0-c build/sum.s.mmb < build/sum.flat.mm0
test "$(grep -c '^axiom' build/sum.flat.mm0)" = 23 && ! grep -q ax_ac build/sum.flat.mm0
python3 controls.py
for f in no-hne weak-law; do if $T/mm0-c build/sum.mmb < controls/$f.flat.mm0 >/dev/null 2>&1; then echo "control $f accepted"; exit 1; fi; done
echo OK
