#!/usr/bin/env bash
# A WASM module with the imports of WASIp1 to an ELF for Linux
# Usage: wasmcc.sh IN.wasm OUT
# WASMCC_DIR has the parts of the compiler, which are built first if they aren't there; else they are built for each run. YA_ELAB is the ya-elab, else the flake's
set -euo pipefail
(($# == 2)) || { sed -n 's/^# Usage: /usage: /p' "$0" >&2; exit 2; }
in=$(realpath -- "$1") out=$(realpath -m -- "$2")
[[ -z ${WASMCC_DIR:-} ]] || { mkdir -p -- "$WASMCC_DIR"; parts=$(realpath -- "$WASMCC_DIR"); }
cd "$(dirname "$(realpath -- "$0")")/../.."
source frontend/wasmcc/build.sh
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
parts=${parts:-$dir}
build_parts "$parts"
compile_module "$parts/front" "$parts/program" "$parts/baseline" "$in" "$dir/out"
mv -T -- "$dir/out" "$out"
