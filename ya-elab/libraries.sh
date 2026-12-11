#!/usr/bin/env bash
# The committed libraries (work/'s tracked .scm files) that the libraries LIB reach through their
# imports, LIB included, copied from WORK (work/ or a copy of it) into OUT at their paths under
# work/; prints their top directories, those the gates give cache.sh prepare
#   ya-elab/libraries.sh WORK OUT LIB...    LIB a library's name's words or its path, no extension
set -euo pipefail
w=$(realpath -e "$1") out=$(realpath -e "$2")
shift 2
cd "$(dirname "$0")/.."
declare -A tracked=() reached=()
while read -r f; do tracked[${f#work/}]=1; done < <(git ls-files 'work/*.scm')

reach() {
	local f=${1// //}.scm lib
	[[ -n ${tracked[$f]:-} && -z ${reached[$f]:-} ]] || return 0
	reached[$f]=1
	while read -r lib; do reach "$lib"; done < <(grep -ohP '\(only \(\K[^()]+(?=\))' "$w/$f")
}

for lib in "$@"; do reach "$lib"; done
((${#reached[@]})) || exit 0
(cd "$w" && printf '%s\0' "${!reached[@]}" | tar --null -T - -cf -) | tar -C "$out" -xf -
printf '%s\n' "${!reached[@]}" | cut -d/ -f1 | sort -u
