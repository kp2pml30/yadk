#!/usr/bin/env bash
# Whether each ../proof/walk-*.mm0 is what its .scm says, or with --write writes them
# Usage: walks.sh [YA-ELAB [--write]]
set -euo pipefail
lisp=${1:-ya-elab} write=${2:-}
[[ -z $write || $write == --write ]] || { echo "usage: walks.sh [YA-ELAB [--write]]" >&2; exit 2; }
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
for unit in backend/baseline/proof/walk-*.scm; do
	unit=${unit%.scm} name=${unit##*/}
	printf '(import (owl toplevel) (only (backend baseline proof %s) mm0))\n(define main (λ (sys) (write-stdout sys mm0) 0))\n' "$name" >"$dir/$name.scm"
	"$lisp" -I elab -I . "$dir/$name.scm" >"$dir/$name.mm0"
	if [[ $write ]]; then
		cp -- "$dir/$name.mm0" "$unit.mm0"
	else
		cmp -- "$dir/$name.mm0" "$unit.mm0" || { echo "walks: write them again with walks.sh YA-ELAB --write" >&2; exit 1; }
	fi
done
