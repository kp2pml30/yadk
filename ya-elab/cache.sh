#!/usr/bin/env bash
# The result cache of transpiled units (ELABORATOR.md E9.5), its work done by ya-elab/cache.scm
# (core/cache.scm): a unit's key is the BLAKE3 of the build (the ya-elab image, ya-elab's sources,
# the ya-elab check options that change what it elaborates: --store, --fuel, --param, and the
# libraries that set options), its library's text, the contents of the frozen files it names and
# the keys of the libraries it imports; its entry KEY.mmu, KEY.fasl is what ya-elab check --cache
# wrote for it, KEY.sum their BLAKE3s. The cache is untrusted: the MMU made from it is judged by
# mm0-rs and mm0-c as any other
#   ya-elab/cache.sh prepare LISP ROOT CACHE NEW DIR... [-- CHECK-ARG...]
#     every library ROOT/DIR/**.scm that is a unit: on a hit, the entry is copied into NEW/hit and
#     the unit's declarations are replaced by (cached F "NEW/hit/KEY"), and a hit no kept library
#     imports helpers of is cut to its F; else its unit gets the key, for ya-elab check --cache NEW
#     to write. An entry that does not match its sum is a miss, made again. CHECK-ARG are the run's
#     ya-elab check arguments; ROOT holds its proof file
#   ya-elab/cache.sh publish LISP NEW CACHE
#     the entries of NEW summed and written into CACHE, each file atomically, the sum last; publish
#     after the verdict. Then the least recently hit or published entries are removed while CACHE
#     holds more than $YA_ELAB_CACHE_MIB MiB (default 4096): a running gate reads its own copies
#   ya-elab/cache.sh sum LISP DIR KEY
#     DIR/KEY.sum made again for DIR/KEY.mmu and DIR/KEY.fasl
# CACHE is $YA_ELAB_CACHE, else $XDG_CACHE_HOME/ya-elab
set -euo pipefail
cd "$(dirname "$0")/.."

prepare() {
	local lisp=$1 root=$2 cache=$3 new=$4
	shift 4
	local dirs=() args=()
	while (($#)) && [[ $1 != -- ]]; do
		dirs+=("$1")
		shift
	done
	(($# == 0)) || { shift && args=("$@"); }
	mkdir -p "$cache" "$new/hit"
	new=$(realpath "$new")
	# where ya-elab check --cache NEW keeps what it reads of the .mm0
	realpath "$cache" >"$new/cache"
	local store=c fuel=file param= i
	for ((i = 0; i < ${#args[@]} - 1; i++)); do
		case ${args[i]} in
		--store) store=${args[i + 1]} ;;
		--fuel) fuel=${args[i + 1]} ;;
		--param) param=${args[i + 1]} ;;
		esac
	done
	local build files roots
	mapfile -t build < <(find ya-elab/core ya-elab/mm0 ya-elab/out -name '*.scm' | sort)
	mapfile -t files < <(for d in "${dirs[@]}"; do find "$root/$d" -name '*.scm'; done | sort)
	mapfile -t roots < <(find "$root" -maxdepth 1 -name '*.scm' | sort)
	"$lisp" ya-elab/cache.scm prepare "$root" "$cache" "$new" "$store" "$fuel" "$param" \
		--build "${build[@]}" --files "${files[@]}" --roots "${roots[@]}"
}

publish() {
	local lisp=$1 new=$2 cache=$3 keys=() m
	mkdir -p "$cache"
	for m in "$new"/*.mmu; do
		[[ -e $m ]] && keys+=("$(basename "$m" .mmu)")
	done
	((${#keys[@]} == 0)) || "$lisp" ya-elab/cache.scm publish "$new" "$cache" "${keys[@]}"
	sweep "$cache"
}

# over its size, the memos of prepare and ya-elab check (CACHE/prepare, CACHE/mm0) removed, then
# the least recently hit or published entries (by their sums' times), down to 90 % of the
# size, while the cache is over it
sweep() {
	local cache=$1 max=$((${YA_ELAB_CACHE_MIB:-4096} * 1024)) total k
	total=$(du -sk "$cache" | cut -f1)
	((total > max)) || return 0
	rm -rf -- "$cache/prepare" "$cache/mm0"
	total=$(du -sk "$cache" | cut -f1)
	while read -r k; do
		((total > max * 9 / 10)) || break
		total=$((total - $(du -ck -- "$cache/$k".{sum,mmu,fasl} 2>/dev/null | tail -1 | cut -f1)))
		rm -f -- "$cache/$k".{sum,mmu,fasl}
	done < <(find "$cache" -maxdepth 1 -name '*.sum' -printf '%T@ %f\n' | sort -n | sed 's/^[^ ]* //; s/\.sum$//')
}

cmd=${1:?usage: cache.sh prepare LISP ROOT CACHE NEW DIR... [-- CHECK-ARG...] | publish LISP NEW CACHE | sum LISP DIR KEY}
shift
case $cmd in
prepare) prepare "$@" ;;
publish) publish "$@" ;;
sum) "$1" ya-elab/cache.scm sum "${@:2}" ;;
*) echo "cache.sh: unknown command $cmd" >&2 && exit 2 ;;
esac
