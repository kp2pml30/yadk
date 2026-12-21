#!/usr/bin/env bash
# The committed libraries (the tracked .scm files of the roots, roots.sh) that the libraries LIB reach
# through their imports, LIB included, copied from TREE (this repository or a copy of it) into OUT, each
# at the path that is its name; prints their top directories. A LIB given with
# --root must be committed; another LIB (an import, as a gate collects them) names a committed
# library when its first word is a directory of committed libraries, and then it must be one.
# An existing .scm of a root that is not tracked, or a tracked one missing from TREE, is an error
#   elab/libraries.sh TREE OUT [--root LIB | LIB]...    LIB a library's name's words or its path, no extension
set -euo pipefail
w=$(realpath -e "$1") out=$(realpath -e "$2")
shift 2
cd "$(dirname "$0")/.."
source elab/roots.sh

fail() {
	printf 'libraries.sh: %s\n' "$@" >&2
	exit 1
}

# tracked: the paths of the libraries, which are their names
declare -A tracked=() dirs=() reached=()
while read -r p; do
	tracked[$p]=1
	dirs[${p%%/*}]=1
done < <(git ls-files -- "${source_roots[@]/%//*.scm}")

# the gates' trees hold these next to the copied directories
for x in "${!dirs[@]}"; do
	case $x in
	core | mm0 | out | t | hello | stage | dirs | new | new.*) fail "$x: a directory of committed libraries named as a gate's own" ;;
	esac
done

# Include a library path if it belongs to the tracked roots
include() {
	local f=$1
	[[ -z ${reached[$f]:-} ]] || return 0
	if [[ -z ${tracked[$f]:-} ]]; then
		[[ ! -e $w/$f ]] || fail "$f exists but is not tracked"
		[[ -z $2 && -z ${dirs[${f%%/*}]:-} ]] || fail "$1: no committed library of that name"
		return 0
	fi
	[[ -e $w/$f ]] || fail "$f is tracked but missing from $w"
	reached[$f]=1
}

while (($#)); do
	if [[ $1 == --root ]]; then
		lib=${2:?--root takes a library}
		include "${lib// //}.scm" 1
		shift
	else
		include "${1// //}.scm" ''
	fi
	shift
done
((${#reached[@]})) || exit 0
entries=()
for f in "${!reached[@]}"; do entries+=("$w/$f"); done
imports=$(ya-lisp elab/library-paths.scm "${YA_ELAB_CACHE:-}" "${entries[@]}" -- "$w")
while IFS= read -r f; do [[ -z $f ]] || include "$f" ''; done <<<"$imports"
printf '%s\0' "${!reached[@]}" | tar -C "$w" --null -T - -cf - | tar -C "$out" -xf -
printf '%s\n' "${!reached[@]}" | cut -d/ -f1 | sort -u
