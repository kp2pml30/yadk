#!/usr/bin/env bash
# The result cache of transpiled units (ELABORATOR.md E9.5): a unit's key is the SHA-256 of the
# build (ya-lisp, ya-elab's sources), the ya-elab check options that change what it elaborates
# (--store, --fuel), its library's text, the contents of the frozen files it names and the keys of
# the units it imports; its entry KEY.mmu, KEY.mm0 is what ya-elab check --cache wrote for it, with
# KEY.sum their SHA-256. The cache is untrusted: the MMU made from it is judged by mm0-rs and mm0-c
# as any other
#   ya-elab/cache.sh prepare LISP ROOT CACHE NEW DIR... [-- CHECK-ARG...]
#     every library ROOT/DIR/**.scm that is a unit: on a hit, the entry is linked into NEW/hit and
#     checked there, and the unit's declarations are replaced by (cached F "NEW/hit/KEY"); else its
#     unit gets the key, for ya-elab check --cache NEW to write. An entry that does not match its sum
#     is a miss, made again. CHECK-ARG are the run's ya-elab check arguments; ROOT holds its proof file
#   ya-elab/cache.sh publish NEW CACHE
#     the entries of NEW summed and moved into CACHE, each file by a rename, the sum last; publish
#     after the verdict. Then the least recently hit or published entries are removed while CACHE
#     holds more than $YA_ELAB_CACHE_MIB MiB (default 4096): a running gate reads its own links,
#     which a rename or a removal in CACHE does not change
# CACHE is $YA_ELAB_CACHE, else $XDG_CACHE_HOME/ya-elab
set -euo pipefail
cd "$(dirname "$0")/.."

# the heads of declaration forms, which a hit replaces
decls='theorem|def|term|sort|axiom|delimiter|prefix|infixl|infixr|coercion|notation'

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
	local store=c fuel=file i
	for ((i = 0; i < ${#args[@]} - 1; i++)); do
		case ${args[i]} in
		--store) store=${args[i + 1]} ;;
		--fuel) fuel=${args[i + 1]} ;;
		esac
	done
	local build
	build=$({
		readlink -e "$lisp"
		echo "store $store fuel $fuel"
		find ya-elab/core ya-elab/mm0 ya-elab/out -name '*.scm' -print0 | sort -z | xargs -0 sha256sum
	} | sha256sum | cut -d' ' -f1)
	declare -A key
	local hits=0 misses=0 bad=0
	# unit FILE: its key in key[FILE], its imports' first
	unit() {
		local f=$1 deps=() lib p
		[[ -z ${key[$f]:-} ]] || return 0
		while read -r lib; do
			p="$root/${lib// //}.scm"
			[[ -e $p ]] || continue
			unit "$p"
			deps+=("${key[$p]}")
		done < <(sed -n '/^\t(export /q; s/.*(only (\([^()]*\)) .*/\1/p' "$f")
		key[$f]=$({
			echo "$build"
			sha256sum <"$f"
			# the frozen files it reads, relative to the proof file
			while read -r p; do
				[[ -z $p ]] || { sha256sum <"$root/$p" || echo missing; } 2>/dev/null
			done < <(sed -n 's/^\t\t(frozen F "\([^"]*\)"\( "\([^"]*\)"\)\?.*/\1\n\3/p' "$f")
			printf '%s\n' "${deps[@]}"
		} | sha256sum | cut -d' ' -f1)
	}
	local f k files=() d
	for d in "${dirs[@]}"; do
		mapfile -t -O "${#files[@]}" files < <(find "$root/$d" -name '*.scm' | sort)
	done
	for f in "${files[@]}"; do
		if grep -qP '^\t\t\(define F \(unit "[^"]*"\)\)$' "$f"; then unit "$f"; fi
	done
	for f in "${files[@]}"; do
		k=${key[$f]:-}
		[[ -n $k ]] || continue
		# this run's links of the entry, checked against the sum: a publish of another run replaces
		# CACHE's names, never these files
		local ok=
		if [[ -e $cache/$k.sum ]] && cp -- "$cache/$k.sum" "$new/hit/$k.sum" 2>/dev/null; then
			ok=1
			for x in mmu mm0; do
				ln -f -- "$cache/$k.$x" "$new/hit/$k.$x" 2>/dev/null || cp -- "$cache/$k.$x" "$new/hit/$k.$x" 2>/dev/null || ok=
			done
			[[ -z $ok ]] || (cd "$new/hit" && sha256sum --quiet --status -c "$k.sum") || { ok= && bad=$((bad + 1)); }
		fi
		if [[ -n $ok ]]; then
			hits=$((hits + 1))
			touch -c -- "$cache/$k.sum"
			awk -v entry="$new/hit/$k" -v heads="^\t\t[(]($decls) F[ )]" '
				{ lines[NR] = $0 }
				END {
					sub(/\)\)$/, "", lines[NR])
					keep = 1; done = 0
					for (i = 1; i <= NR; i++) {
						if (lines[i] ~ /^\t\t[^\t]/) {
							keep = lines[i] !~ heads
							if (!keep && !done) { print "\t\t(cached F \"" entry "\")"; done = 1 }
						}
						if (keep && lines[i] != "") print lines[i]
					}
					print "\t\t))"
				}' "$f" >"$f.stub"
			mv -- "$f.stub" "$f"
		else
			rm -f -- "$new/hit/$k".{sum,mmu,mm0}
			misses=$((misses + 1))
			sed -i "s|^\t\t(define F (unit \"\([^\"]*\)\"))$|\t\t(define F (unit \"\1\" \"$k\"))|" "$f"
		fi
	done
	echo "cache: $hits hits, $misses misses, $bad entries that did not match their sum made again"
}

publish() {
	local new=$1 cache=$2 k
	mkdir -p "$cache"
	for m in "$new"/*.mmu; do
		[[ -e $m ]] || continue
		k=$(basename "$m" .mmu)
		(cd "$new" && sha256sum "$k.mmu" "$k.mm0" >"$k.sum")
		for x in mmu mm0 sum; do
			cp -- "$new/$k.$x" "$cache/.$k.$x.$$"
			mv -f -- "$cache/.$k.$x.$$" "$cache/$k.$x"
		done
	done
	sweep "$cache"
}

# the least recently hit or published entries (by their sums' times) removed, down to 90 % of the
# size, while the entries are over it. A publish's temporary files and entry files without a sum,
# left by a publish that died, are removed once a day old: no run lasts that long
sweep() {
	local cache=$1 max=$((${YA_ELAB_CACHE_MIB:-4096} * 1024)) total k f
	find "$cache" -maxdepth 1 -type f -name '.*' -mmin +1440 -delete
	for f in "$cache"/*.mmu "$cache"/*.mm0; do
		[[ -e $f && ! -e ${f%.*}.sum ]] || continue
		find "$f" -mmin +1440 -delete
	done
	total=$(find "$cache" -maxdepth 1 -name '*.sum' -printf '%f\n' | sed 's/\.sum$//' |
		while read -r k; do du -k -- "$cache/$k".{sum,mmu,mm0} 2>/dev/null || true; done | awk '{ t += $1 } END { print t + 0 }')
	((total > max)) || return 0
	while read -r k; do
		((total > max * 9 / 10)) || break
		total=$((total - $(du -ck -- "$cache/$k".{sum,mmu,mm0} 2>/dev/null | tail -1 | cut -f1)))
		rm -f -- "$cache/$k".{sum,mmu,mm0}
	done < <(find "$cache" -maxdepth 1 -name '*.sum' -printf '%T@ %f\n' | sort -n | sed 's/^[^ ]* //; s/\.sum$//')
}

cmd=${1:?usage: cache.sh prepare LISP ROOT CACHE NEW DIR... [-- CHECK-ARG...] | publish NEW CACHE}
shift
case $cmd in
prepare) prepare "$@" ;;
publish) publish "$@" ;;
*) echo "cache.sh: unknown command $cmd" >&2 && exit 2 ;;
esac
