#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
m=${1:?module basename}
mkdir -p build
python3 ../R2.3/mkmm0.py "$m.mm1" "$m.mm0"
../../tools/bin/mm0-rs compile -W -s "$m.mm1" "build/${m##*/}.mmb"
../../tools/bin/mm0-rs join "$m.mm0" "build/${m##*/}.flat.mm0"
../../tools/bin/mm0-c "build/${m##*/}.mmb" < "build/${m##*/}.flat.mm0"
