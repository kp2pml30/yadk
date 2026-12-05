#!/usr/bin/env bash
set -eu
here=$(realpath "$(dirname "$0")"); bin=$(realpath "$here/../../../tools/bin"); export PYTHONDONTWRITEBYTECODE=1 RUST_MIN_STACK=67108864
k=${1:-add1}; dir="$here/$k"; mkdir -p "$dir"; python "$here/transport.py" "$k"
"$bin/mm0-rs" compile -W -s "$dir/word.mm1" "$dir/word.mmb"
"$bin/mm0-rs" join "$dir/word.mm0" "$dir/flat.mm0"
"$bin/mm0-c" "$dir/word.mmb" < "$dir/flat.mm0"
if [[ $k != base ]]; then
  python "$here/transport.py" "$k" --wrong
  if "$bin/mm0-c" "$dir/word.mmb" < "$dir/wrong.mm0"; then echo 'wrong literal accepted'; exit 2; fi
fi
wc -c "$dir/word.mmb"
