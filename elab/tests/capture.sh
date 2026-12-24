#!/usr/bin/env bash
# elab/mm0-capture.scm: the captures of tests/capture/cases.mm0 are those of cases.out, a wb_module that had some is reported, and the
# tracked .mm0 of the roots have none
# Usage: capture.sh YA-LISP SCRATCH
set -euo pipefail
lisp=$1 scratch=$2
cd "$(dirname "$0")/../.."
source elab/roots.sh

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

t=elab/tests/capture
"$lisp" elab/mm0-capture.scm $t/cases.mm0 >"$scratch/capture.out" && fail "capture: cases.mm0 passes"
diff -u $t/cases.out "$scratch/capture.out" || fail "capture: other captures in cases.mm0"
"$lisp" elab/mm0-capture.scm $t/code-section.mm0 >"$scratch/capture.out" && fail "capture: code-section.mm0 passes"
for x in 'v for {x} is free in X' 'p for {p} is free in P'; do
	grep -qF "old_code: wb_sized: captured: $x" "$scratch/capture.out" || fail "capture: not reported in code-section.mm0: $x"
done
git ls-files -z -- "${source_roots[@]/%//*.mm0}" >"$scratch/statements"
mapfile -d '' files <"$scratch/statements"
((${#files[@]} > 0)) || fail "capture: no tracked .mm0 files"
"$lisp" elab/mm0-capture.scm "${files[@]}" || fail "capture: failed"
echo "capture: ${#files[@]} files OK"
