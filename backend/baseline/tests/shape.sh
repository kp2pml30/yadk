#!/usr/bin/env bash
# Whether what ../proof/shape-facts.scm says of the start of each block follows at all blocks that go there, and gives each hypothesis of ../proof/walk-*.mm0; with --write
# infers it and ../proof/shape-calls.scm again, which takes minutes
# Usage: shape.sh [YA-ELAB [--write]]
set -euo pipefail
lisp=${1:-ya-elab} write=${2:-}
[[ -z $write || $write == --write ]] || { echo "usage: shape.sh [YA-ELAB [--write]]" >&2; exit 2; }
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
facts=backend/baseline/proof/shape-facts.scm
if [[ $write ]]; then
	printf '(import (owl toplevel) (backend baseline tests shape))\n(define main infer-shape)\n' >"$dir/infer.scm"
	"$lisp" -I elab -I . "$dir/infer.scm" >"$dir/facts"
	cp -- "$dir/facts" "$facts"
	printf '(import (owl toplevel) (backend baseline tests shape) (backend baseline proof shape-facts))\n(define main (λ (sys) (write-calls sys shape-facts)))\n' >"$dir/calls.scm"
	"$lisp" -I elab -I . "$dir/calls.scm" >"$dir/calls"
	cp -- "$dir/calls" backend/baseline/proof/shape-calls.scm
fi
printf '(import (owl toplevel) (backend baseline tests shape) (backend baseline proof shape-facts) (backend baseline proof shape-calls))\n(define main (λ (sys) (check-shape sys shape-facts shape-calls)))\n' >"$dir/check.scm"
"$lisp" -I elab -I . "$dir/check.scm"
