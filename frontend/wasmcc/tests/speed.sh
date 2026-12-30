#!/usr/bin/env bash
# The rows of the table of times in ../README.md: the modules of ./speed, or the FILEs with imports of WASIp1, compiled and run by the compiler and by wasmtime
# Usage: speed.sh PARTS [FILE ...], where PARTS has front, program and baseline; the least time of 5 runs, in ms. A run of wasmtime has its module compiled before
# With wasm-tools and wasmtime as WASM_TOOLS and WASMTIME or in the PATH
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 4G "$@"
parts=$(realpath -- "$1") files=()
for f in "${@:2}"; do files+=("$(realpath -- "$f")"); done
tools=${WASM_TOOLS:-wasm-tools} wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../.."
source frontend/wasmcc/build.sh
((${#files[@]})) || files=(frontend/wasmcc/tests/speed/*.wat)
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
# COMMAND ...: the least time in ms as `ms`, and the status as `status`
least() {
	local i from to
	ms=
	for i in 1 2 3 4 5; do
		from=${EPOCHREALTIME/./} status=0
		"$@" >/dev/null 2>&1 </dev/null || status=$?
		to=${EPOCHREALTIME/./}
		[[ -n $ms ]] && ((ms <= to - from)) || ms=$((to - from))
	done
	ms=$(((ms + 500) / 1000))
}
echo '| Program | octets | wasmcc: compile | run | wasmtime: compile | run |'
echo '|---|---|---|---|---|---|'
for f in "${files[@]}"; do
	"$tools" parse "$f" -o "$dir/in.wasm"
	least compile_module "$parts/front" "$parts/program" "$parts/baseline" "$dir/in.wasm" "$dir/out"
	((status == 0)) || { echo "speed: $f: the compiler ends with $status" >&2; exit 1; }
	row="| $(basename -- "$f") | $(stat -c %s "$dir/in.wasm") | $ms"
	least "$dir/out"
	row+=" | $ms" want=$status
	least "$wasmtime" compile -C cache=n "$dir/in.wasm" -o "$dir/in.cwasm"
	row+=" | $ms"
	least "$wasmtime" run --allow-precompiled "$dir/in.cwasm"
	((status == want)) || { echo "speed: $f: status $want, not $status" >&2; exit 1; }
	echo "$row | $ms |"
done
