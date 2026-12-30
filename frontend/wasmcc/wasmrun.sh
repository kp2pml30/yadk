#!/usr/bin/env bash
# Runs a WASM module with the imports of WASIp1, and compiles it the first time
# Usage: wasmrun.sh IN.wasm [ARGS]
# WASMRUN_CACHE, or ~/.cache/wasmrun, has a directory by the hash of the compiler, with its parts and the programs by the hash of the module. Nothing in it is ever deleted.
# The hash of the compiler is that of all sources that it may come from, or of the parts in WASMCC_DIR if this is set. YA_ELAB is as for wasmcc.sh
set -euo pipefail
(($# >= 1)) || { sed -n 's/^# Usage: /usage: /p' "$0" >&2; exit 2; }
root=$(realpath -- "$(dirname "$0")/../..") in=$(realpath -- "$1") name=${1##*/}
shift
cache=${WASMRUN_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/wasmrun}
mkdir -p -- "$cache"
cache=$(realpath -- "$cache")
compiler_files() {
	if [[ -n ${WASMCC_DIR:-} ]]; then cat -- "$WASMCC_DIR"/{front,program,baseline}; return; fi
	echo "${YA_ELAB:-}"
	cd "$root"
	find backend bootstrap cmd elab frontend libs model -name tests -prune -o \( -name '*.scm' -o -name '*.myair' -o -path 'frontend/wasmcc/*.sh' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum
}
compiler=$(compiler_files | sha256sum) module=$(sha256sum <"$in")
home=$cache/${compiler%% *}
program=$home/${module%% *}
if [[ ! -x $program ]]; then
	# all comes to its place by `mv`, so runs at the same time do no harm
	mkdir -p -- "$home"
	dir=$(mktemp -d -p "$cache") got=0
	trap 'rm -rf -- "$dir"' EXIT
	parts=${WASMCC_DIR:-$home/parts}
	[[ -d $parts ]] || parts=$dir/parts
	WASMCC_DIR=$parts "$root/frontend/wasmcc/wasmcc.sh" "$in" "$dir/out" || got=$?
	if [[ $parts == "$dir/parts" && -x $parts/baseline ]]; then mv -T -- "$parts" "$home/parts" 2>/dev/null || [[ -d $home/parts ]]; fi
	((got == 0)) || exit "$got"
	mv -T -- "$dir/out" "$program"
	rm -rf -- "$dir"
fi
exec -a "$name" "$program" "$@"
