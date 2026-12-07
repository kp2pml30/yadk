#!/usr/bin/env bash
# Run from this directory. Only proofs matching the public interfaces count.
set -euo pipefail
b=../../../tools/bin
for m in sets omega induction finite unique noconfusion recursion fold invariant equations function compare graph order; do
  "$b/mm0-rs" join "$m.mm0" "$m.flat.mm0"
  "$b/mm0-rs" compile -W "$m.mm1" "$m.mmb"
  "$b/mm0-c" "$m.mmb" < "$m.flat.mm0"
done
for m in function compare graph; do
  "$b/mm0-rs" compile -W -s "$m.mm1" "$m.stripped.mmb"
  "$b/mm0-c" "$m.stripped.mmb" < "$m.flat.mm0"
  wc -c "$m.mmb" "$m.stripped.mmb" "$m.flat.mm0"
  awk '/^axiom /{a++} /^theorem /{t++} /^def /{d++} END{print a,"axiom;",t,"theorem;",d,"def lines"; exit a!=23}' "$m.flat.mm0"
done
