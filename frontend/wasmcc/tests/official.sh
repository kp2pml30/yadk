#!/usr/bin/env bash
# The official tests of WASM: each `*.wast` in the DIRs, with what is left out and why. A failed command is a line `FAILED FILE:LINE: ...` and the status 1
# Usage: official.sh YA-ELAB [--lines] DIR ...; with --lines each command that is left out has its line. With wasm-tools as WASM_TOOLS or in the PATH
# The DIRs are `test/core` of github.com/WebAssembly/spec at the tag `wg-1.0`, and of github.com/WebAssembly/tail-call at 4ae98e4 a directory with only `return_call.wast` and
# `return_call_indirect.wast`, as its other files are of a later WASM
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 4G "$@"
lisp=$(realpath -- "$1") args=()
for a in "${@:2}"; do [[ $a == --lines ]] || a=$(realpath -- "$a"); args+=("$a"); done
cd "$(dirname "$0")/../../.."
source frontend/wasmcc/build.sh
ulimit -c 0
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
build_front "$dir/front" & front=$!
build_baseline "$dir/baseline" & baseline=$!
build_runtime "$dir/calls" "" $wasmcc/tests/calls.myair
wait "$front"
wait "$baseline"
mkdir "$dir/files"
python3 -I $wasmcc/tests/official.py "$dir" "$dir/files" 6 "${args[@]}"
