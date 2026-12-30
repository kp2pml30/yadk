#!/usr/bin/env bash
# A WASM module with the imports of WASIp1 to an ELF for Linux
# Usage: wasmcc.sh IN.wasm OUT
# WASMCC_DIR has the parts of the compiler, which are built first if they aren't there; else they are built for each run. YA_ELAB is the ya-elab, else the flake's
set -euo pipefail
(($# == 2)) || { sed -n 's/^# Usage: /usage: /p' "$0" >&2; exit 2; }
in=$(realpath -- "$1") out=$(realpath -m -- "$2")
[[ -z ${WASMCC_DIR:-} ]] || { mkdir -p -- "$WASMCC_DIR"; parts=$(realpath -- "$WASMCC_DIR"); }
cd "$(dirname "$0")/../.."
source frontend/wasmcc/build.sh
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
parts=${parts:-$dir}
[[ -x $parts/front && -s $parts/program && -x $parts/baseline ]] || lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
[[ -x $parts/front ]] || build_front "$parts/front"
[[ -s $parts/program ]] || build_program "$parts/program"
[[ -x $parts/baseline ]] || build_baseline "$parts/baseline"
compile_module "$parts/front" "$parts/program" "$parts/baseline" "$in" "$dir/out"
mv -T -- "$dir/out" "$out"
