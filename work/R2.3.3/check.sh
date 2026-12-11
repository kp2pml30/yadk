#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
T=../../tools/bin
mkdir -p build
# One R0.2b copy, byte-identical; the unchanged word interface; R1.1.1 staged from pinned producer bytes
(cd lib && find . -type f -name '*.mm[01]') | while read -r f; do cmp "lib/$f" "../R0.2b/$f"; done
# R2.3 is committed as .scm since its switch: the .mm1 at its switch commit, ../R2.3/switch.sha
git show "$(<../R2.3/switch.sha):work/R2.3/yair/word.mm1" | cmp yair/word.mm1 -
python3 -B stage.py
if grep -rnw 'sorry' --include='*.mm1' lib yair stage controls; then exit 1; fi
for f in yair/*.mm1; do python3 mkmm0.py "$f" "${f%1}0"; done
for f in controls/*-contract.mm1; do
  "$T/mm0-rs" compile -W "$f" "build/$(basename "$f" .mm1).mmb"
done
"$T/mm0-rs" compile -W yair/verified.mm1 build/verified.mmb
"$T/mm0-rs" compile -W -s yair/verified.mm1 build/verified.s.mmb
"$T/mm0-rs" join yair/verified.mm0 build/verified.flat.mm0
for f in build/verified{,.s}.mmb; do "$T/mm0-c" "$f" < build/verified.flat.mm0; done
python3 -B controls.py
for f in build/controls/*.flat.mm0; do
  name=$(basename "$f" .flat.mm0)
  if "$T/mm0-c" build/verified.mmb < "$f" > "build/controls/$name.log" 2>&1; then
    echo "Unexpectedly accepted: $name" >&2; exit 1
  else
    rc=$?
    test "$rc" = 255
    echo "Rejected $name (mm0-c exit $rc)"
  fi
done
sha256sum build/verified{.mmb,.s.mmb,.flat.mm0} > build/verified.sha256
printf 'OK\n'
