#!/usr/bin/env bash
# Replay R2.5.1 from producer inputs; the last line is OK
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 RUST_MIN_STACK=67108864
python3 stage.py
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
python3 quote/numbers.py > "$tmp/numbers.mm1"
cmp quote/numbers.mm1 "$tmp/numbers.mm1"
for m in pair ast reach lemmas numbers progress denote env fixtures link quote; do
  python3 ../R2.3/mkmm0.py "quote/$m.mm1" "$tmp/$m.mm0"
  cmp "quote/$m.mm0" "$tmp/$m.mm0"
done
echo 'Generated numbers.mm1 and the 11 .mm0 interfaces match'
if grep -nw sorry quote/*.mm1; then exit 1; fi
python3 -u ../R1.2.1/replay.py quote/quote
