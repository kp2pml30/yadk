#!/usr/bin/env bash
# Whether the .mm0 of the units below, those of layer 1 in ../proof/README.md, is what its .scm says, or with --write writes them
# Usage: safe.sh [YA-ELAB [--write]]
set -euo pipefail
lisp=${1:-ya-elab} write=${2:-}
[[ -z $write || $write == --write ]] || { echo "usage: safe.sh [YA-ELAB [--write]]" >&2; exit 2; }
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
for unit in backend/baseline/proof/{targets,invariant,members,kept,rows,read}.scm backend/baseline/proof/{safe,keep}-*.scm backend/baseline/proof/{whole,rowed,read-blocks,read-all,log,logged,recorded,logged-blocks,logged-all}.scm; do
	unit=${unit%.scm} name=${unit##*/}
	printf '(import (owl toplevel) (only (backend baseline proof %s) mm0))\n(define main (λ (sys) (write-stdout sys mm0) 0))\n' "$name" >"$dir/$name.scm"
	"$lisp" -I elab -I . "$dir/$name.scm" >"$dir/$name.mm0"
	if [[ $write ]]; then
		cp -- "$dir/$name.mm0" "$unit.mm0"
	else
		cmp -- "$dir/$name.mm0" "$unit.mm0" || { echo "safe: write them again with safe.sh YA-ELAB --write" >&2; exit 1; }
	fi
done
