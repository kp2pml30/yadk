#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
bin=../../../tools/bin
export RUST_MIN_STACK=67108864
"$bin/mm0-rs" compile -W -s bridge.mm1 bridge.mmb
"$bin/mm0-rs" join bridge.mm0 bridge.flat.mm0
"$bin/mm0-c" bridge.mmb < bridge.flat.mm0
