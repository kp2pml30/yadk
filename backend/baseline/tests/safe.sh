#!/usr/bin/env bash
# Whether the .mm0 of the units below, those of layer 1 in ../proof/README.md, is what its .scm says, or with --write writes them
# Usage: safe.sh [YA-ELAB [--write [UNIT...]]]
set -euo pipefail
lisp=${1:-ya-elab} write=${2:-}
[[ -z $write || $write == --write ]] || { echo "usage: safe.sh [YA-ELAB [--write [UNIT...]]]" >&2; exit 2; }
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
units=(targets invariant members kept rows read)
for unit in backend/baseline/proof/{safe,keep}-*.scm; do unit=${unit%.scm} units+=("${unit##*/}"); done
units+=(whole rowed read-blocks read-all log logged recorded logged-blocks logged-all start-state start-blocks start-keeps start-entry start-next start-arena start-tables start-memory start-way start-whole start-registers start-areas start-front start-trace start-program open-walks open-blocks open-all)
(($# < 3)) || units=("${@:3}")
# 1 program for all, so that each library is evaluated once
{
	echo '(import (owl toplevel)'
	for name in "${units[@]}"; do echo "	(prefix (only (backend baseline proof $name) mm0) $name:)"; done
	echo ')'
	echo '(define main (λ (sys)'
	for name in "${units[@]}"; do echo "	(write-stdout sys \"@@ $name\\n\") (write-stdout sys $name:mm0)"; done
	echo '	0))'
} >"$dir/all.scm"
"$lisp" -I elab -I . "$dir/all.scm" >"$dir/all"
awk -v dir="$dir" '/^@@ / { file = dir "/" $2 ".mm0"; next } { print >file }' "$dir/all"
for name in "${units[@]}"; do
	unit=backend/baseline/proof/$name.mm0
	if [[ $write ]]; then
		cp -- "$dir/$name.mm0" "$unit"
	else
		cmp -- "$dir/$name.mm0" "$unit" || { echo "safe: write them again with safe.sh YA-ELAB --write" >&2; exit 1; }
	fi
done
