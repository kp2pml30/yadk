#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tools=../../../tools/bin
for m in encoding dispatch empty; do
  python3 ../../R2.3/mkmm0.py "$m.mm1" "$m.mm0"
done
"$tools/mm0-rs" compile -W -s empty.mm1 empty.mmb
"$tools/mm0-rs" join empty.mm0 empty.flat.mm0
"$tools/mm0-c" empty.mmb < empty.flat.mm0
perl -pe 's/yRun Add n t/yRun Sub n t/g' empty.flat.mm0 > swapped.flat.mm0
if cmp -s empty.flat.mm0 swapped.flat.mm0; then echo 'missing Add mutation' >&2; exit 1; fi
if "$tools/mm0-c" empty.mmb < swapped.flat.mm0 > swapped.log 2>&1; then echo 'swapped Add/Sub accepted' >&2; exit 1; fi
echo OK
