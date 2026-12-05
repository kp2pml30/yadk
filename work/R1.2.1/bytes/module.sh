#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
m=${1:?module}
rs=../../../tools/bin/mm0-rs
"$rs" compile -W -s "$m.mm1" "$m.mmb" >"$m.log" 2>&1
"$rs" join "$m.mm0" "$m.flat.mm0"
../../../tools/bin/mm0-c "$m.mmb" <"$m.flat.mm0"
