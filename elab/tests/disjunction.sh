#!/usr/bin/env bash
# Usage: disjunction.sh YA-ELAB SCRATCH
set -euo pipefail
export YA_LISP_JOBS=1
lisp=$(realpath "$1")
s=$(realpath "$2")/disjunction
cd "$(dirname "$0")/../.."
mkdir -p "$s/t"
ln -s "$PWD"/elab/{core,mm0,out} "$PWD/logic" "$s/"
cp elab/tests/disjunction/main.scm "$s/"
fixture=elab/tests/disjunction/disjunction.scm
"$lisp" elab/mm0-join.scm "$PWD/logic/zf/set.mm0" "$s/set.mm0"
# Only the opt-in changes between these runs. Keep the same names and goals.
for store in c ref; do
	sed '/# NEGATIVE/,$d' "$fixture" >"$s/t/disjunction.scm"
	echo '))' >>"$s/t/disjunction.scm"
	"$lisp" "$s/main.scm" check --store "$store" --cache "$s/$store" --out "$s/ok.mmb"
	mm0-c "$s/ok.mmb" <"$s/set.mm0"
	sed -e '/# PAIRED/,/# END PAIRED/ {s/(by gather or)/(by gather)/g;s/collect-or/collect/g;}' "$fixture" >"$s/t/disjunction.scm"
	code=0
	"$lisp" "$s/main.scm" check --store "$store" --cache "$s/$store" --errors sexp >"$s/log" 2>&1 || code=$?
	[[ $code == 1 ]]
	sed -n -e 's/^(error (kind \([^)]*\)).*(decl \([^)]*\)) (path (\([^)]*\))).*(message "\(.*\)") (\(tactic\|expected\) .*/\2 \1 [\3] \4/p' \
		-e 's/^(error (kind tactic).*(decl \([^)]*\)) (message "\(.*\)") (goal .*/\1 tactic \2/p' "$s/log" >"$s/errors"
	[[ $(grep -c '^(error ' "$s/log") == $(wc -l <"$s/errors") ]]
	diff -u elab/tests/disjunction/errors.expect "$s/errors"
done
