#!/usr/bin/env bash
# The result cache of transpiled units (ELABORATOR.md E9.5), its keys, entries and commands in
# core/cache.scm, run as ya-elab/cache.scm
#   ya-elab/cache.sh prepare LISP ROOT CACHE NEW DIR... [-- CHECK-ARG...]
#     prepare of the libraries ROOT/DIR/**.scm, the programs ROOT/*.scm. CHECK-ARG are the run's
#     ya-elab check arguments; ROOT holds its proof file
#   ya-elab/cache.sh publish LISP NEW CACHE
#     the entries of NEW/keys in NEW summed and written into CACHE, each file atomically, the sum last; publish
#     after the verdict. Then the least recently hit or published entries are removed while CACHE's
#     entries and memos hold more than $YA_ELAB_CACHE_MIB MiB (default 4096): a running gate reads
#     its own copies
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
	local build files roots
	mapfile -t build < <(find ya-elab/core ya-elab/mm0 ya-elab/out -name '*.scm' | sort)
	mapfile -t files < <(for d in "${dirs[@]}"; do find "$root/$d" -type f -name '*.scm'; done | sort)
	mapfile -t roots < <(find "$root" -maxdepth 1 -type f -name '*.scm' | sort)
	"$lisp" ya-elab/cache.scm prepare "$root" "$cache" "$new" \
		--build "${build[@]}" --files "${files[@]}" --roots "${roots[@]}" --check "${args[@]}"
}

publish() {
	local lisp=$1 new=$2 cache=$3 keys=() k
	mkdir -p "$cache"
	# the keys this prepare gave, not those of a unit keyed before
	if [[ -e $new/keys ]]; then
		while read -r _ k; do
			[[ ! -e $new/$k.mmu ]] || keys+=("$k")
		done <"$new/keys"
	fi
	((${#keys[@]} == 0)) || "$lisp" ya-elab/cache.scm publish "$new" "$cache" "${keys[@]}"
	sweep "$cache"
}

# KiB of CACHE's entries with their sums and its memos, not what a publish is writing now; other
# publishes rename and remove files while it reads
size() {
	{
		find "$1" -ignore_readdir_race -maxdepth 1 -type f \( -name '*.sum' -o -name '*.mmu' -o -name '*.fasl' \) ! -name '.*' -printf '%k %f\n' || true
		find "$1/prepare" "$1/mm0" -ignore_readdir_race -type f ! -name '.*' -printf '%k memo\n' 2>/dev/null || true
	} | awk '
		$2 == "memo" { total += $1; next }
		{ k = $2; sub(/\.[^.]*$/, "", k); kib[k] += $1 }
		$2 ~ /\.sum$/ { summed[k] = 1 }
		END { for (k in kib) if (k in summed) total += kib[k]; print total + 0 }'
}

# What publishes that died left, temporary files and entry files with no sum, is removed once a
# day old: no run lasts that long. Over its size, the memos of prepare and ya-elab check
# (CACHE/prepare, CACHE/mm0) are removed, then the least recently hit or published entries (by
# their sums' times), down to 90 % of the size, while the cache is over it
sweep() {
	local cache=$1 max=$((${YA_ELAB_CACHE_MIB:-4096} * 1024)) total k f
	find "$cache" -ignore_readdir_race -type f -name '.*' -mmin +1440 -delete || true
	for f in "$cache"/*.mmu "$cache"/*.fasl; do
		[[ -f $f && ! -e ${f%.*}.sum ]] || continue
		find "$f" -maxdepth 0 -type f -mmin +1440 -delete 2>/dev/null || true
	done
	total=$(size "$cache")
	((total > max)) || return 0
	rm -rf -- "$cache/prepare" "$cache/mm0"
	total=$(size "$cache")
	while read -r k; do
		((total > max * 9 / 10)) || break
		total=$((total - $({ du -ck -- "$cache/$k".{sum,mmu,fasl} 2>/dev/null || true; } | tail -1 | cut -f1)))
		rm -f -- "$cache/$k".{sum,mmu,fasl}
	done < <(find "$cache" -ignore_readdir_race -maxdepth 1 -name '*.sum' -printf '%T@ %f\n' | sort -n | sed 's/^[^ ]* //; s/\.sum$//')
}

cmd=${1:?usage: cache.sh prepare LISP ROOT CACHE NEW DIR... [-- CHECK-ARG...] | publish LISP NEW CACHE | sum LISP DIR KEY}
shift
case $cmd in
prepare) prepare "$@" ;;
publish) publish "$@" ;;
sum) "$1" ya-elab/cache.scm sum "${@:2}" ;;
*) echo "cache.sh: unknown command $cmd" >&2 && exit 2 ;;
esac
