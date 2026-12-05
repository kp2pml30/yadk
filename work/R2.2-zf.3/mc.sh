#!/usr/bin/env bash
# Strict compile of one module into build/ (development helper): ./mc.sh core/pair
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864
m=${1:?module}
mkdir -p build
../../tools/bin/mm0-rs compile -W "$m.mm1" "build/${m//\//_}.mmb" 2>&1 | grep -v '^elabbed ' | tee "build/${m//\//_}.log"
