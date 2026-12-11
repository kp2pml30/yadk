#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
T=../../tools/bin
mkdir -p build controls
for f in lib/{basis,library,pairs}/*; do cmp "$f" "../R0.2b/${f#lib/}"; done
# R2.3 is committed as .scm since its switch: the .mm1 at its switch commit, ../R2.3/switch.sha
git show "$(<../R2.3/switch.sha):work/R2.3/yair/word.mm1" | cmp yair/word.mm1 -
if grep -nw 'sorry' lib/{basis,library,pairs}/*.mm1 yair/*.mm1; then exit 1; fi
for f in yair/*.mm1; do python3 mkmm0.py "$f" "${f%1}0"; done
for f in controls/{core,progress,octet,table,store-program,state-link}-contract.mm1; do
  "$T/mm0-rs" compile -W "$f" "build/$(basename "$f" .mm1).mmb"
done
"$T/mm0-rs" compile -W yair/verified.mm1 build/verified.mmb
"$T/mm0-rs" compile -W -s yair/verified.mm1 build/verified.s.mmb
"$T/mm0-rs" join yair/verified.mm0 build/verified.flat.mm0
for f in build/verified{,.s}.mmb; do "$T/mm0-c" "$f" < build/verified.flat.mm0; done
python3 controls.py
for name in no-word-laws no-hne weak-law wrong-arity wrong-type; do
  if "$T/mm0-c" build/verified.mmb < "controls/$name.flat.mm0" > "controls/$name.log" 2>&1; then
    echo "Unexpectedly accepted: $name" >&2; exit 1
  else
    rc=$?
    test "$rc" = 255
    echo "Rejected $name (mm0-c exit $rc)"
  fi
done
python3 -B test_typing.py
sha256sum build/verified{.mmb,.s.mmb,.flat.mm0} > build/verified.sha256
printf 'OK\n'
