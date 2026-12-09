#!/usr/bin/env bash
# good.scm passes tools/purity.scm; bad.scm, unreadable.scm and unclosed-comment.scm report exactly bad.expected
set -euo pipefail
cd "$(dirname "$0")/../.."
lisp=${1:-ya-lisp}
fixtures=tools/tests/purity
"$lisp" tools/purity.scm "$fixtures/good.scm"
report=$(mktemp)
trap 'rm -f -- "$report"' EXIT
if "$lisp" tools/purity.scm "$fixtures/bad.scm" "$fixtures/unreadable.scm" "$fixtures/unclosed-comment.scm" 2>"$report"; then
	echo 'purity checker accepted the negative fixtures' >&2
	exit 1
fi
diff -u "$fixtures/bad.expected" "$report"
