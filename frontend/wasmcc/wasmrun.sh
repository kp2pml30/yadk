#!/usr/bin/env bash
# Runs a WASM module with the imports of WASIp1, and compiles it the first time
# Usage: wasmrun.sh IN.wasm [ARGS]
# WASMRUN_CACHE, or ~/.cache/wasmrun, has a directory by the hash of the compiler, with its parts and the programs by the hash of the module. Nothing in it is ever deleted.
# The hash of the compiler is that of all sources that it may come from, or of the parts in WASMCC_DIR if this is set. YA_ELAB is as for wasmcc.sh
set -euo pipefail
(($# >= 1)) || { sed -n 's/^# Usage: /usage: /p' "$0" >&2; exit 2; }
root=$(realpath -- "$(dirname -- "$(realpath -- "$0")")/../..") in=$(realpath -- "$1") name=${1##*/}
shift
here=$PWD
cache=${WASMRUN_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/wasmrun}
mkdir -p -- "$cache"
cache=$(realpath -- "$cache")
if [[ -n ${WASMCC_DIR:-} ]]; then mkdir -p -- "$WASMCC_DIR"; parts=$(realpath -- "$WASMCC_DIR"); fi
cd "$root"
source frontend/wasmcc/build.sh
sources() {
	if [[ -n ${YA_ELAB:-} ]]; then sha256sum -- "$YA_ELAB"; fi
	find flake.nix flake.lock backend bootstrap cmd elab frontend libs model \( -name '*.scm' -o -name '*.myair' -o -name '*.[ch]' -o -name 'flake.*' -o -path 'frontend/wasmcc/*.sh' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum
}
dir=
trap '[[ -z $dir ]] || rm -rf -- "$dir"' EXIT
if [[ -n ${parts:-} ]]; then
	build_parts "$parts"
	compiler=$(cat -- "$parts"/{front,program,baseline} | sha256sum)
	home=$cache/${compiler%% *}
	mkdir -p -- "$home"
else
	compiler=$(sources | sha256sum)
	home=$cache/${compiler%% *} parts=$cache/${compiler%% *}/parts
	mkdir -p -- "$home"
	if [[ ! -d $parts ]]; then
		dir=$(mktemp -d -p "$cache")
		build_parts "$dir"
		[[ $(sources | sha256sum) == "$compiler" ]] || { echo "wasmrun: the sources of the compiler changed while it was built" >&2; exit 1; }
		mv -T -- "$dir" "$parts" 2>/dev/null || [[ -d $parts ]]
	fi
fi
module=$(sha256sum <"$in")
program=$home/${module%% *}
if [[ ! -x $program ]]; then
	# the hash that counts is that of a copy, as the module may change
	[[ -d $dir ]] || dir=$(mktemp -d -p "$cache")
	cp -- "$in" "$dir/in.wasm"
	module=$(sha256sum <"$dir/in.wasm")
	program=$home/${module%% *}
	compile_module "$parts/front" "$parts/program" "$parts/baseline" "$dir/in.wasm" "$dir/out" "$in"
	mv -T -- "$dir/out" "$program"
fi
[[ -z $dir ]] || rm -rf -- "$dir"
cd -- "$here"
exec -a "$name" "$program" "$@"
