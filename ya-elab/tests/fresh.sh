#!/usr/bin/env bash
# ya-elab/fix-fresh.scm on tests/fresh/before.scm: the calls it leaves are fix.expect's, the rest makes
# after.scm, whose MMB, index included, is that of before.scm and mm0-c accepts
# Usage: fresh.sh YA-LISP SCRATCH
set -euo pipefail
export YA_LISP_JOBS=1
lisp=$(realpath "$1")
s=$(realpath "$2")/fresh
cd "$(dirname "$0")/../.."
fixtures=ya-elab/tests/fresh

fail() {
	printf 'fresh: %s\n' "$@" >&2
	exit 1
}

# tree NAME SOURCE: NAME with SOURCE as the unit
tree() {
	mkdir -p "$s/$1/t"
	ln -s "$PWD"/ya-elab/{core,mm0,out,fix,tests} "$s/$1/"
	cp "$fixtures/main.scm" "$s/$1/"
	cp "$2" "$s/$1/t/fresh.scm"
}

elaborate() {
	"$lisp" "$s/$1/main.scm" check --out "$s/$1.mmb" >"$s/$1.out" 2>"$s/$1.err" || fail "$1:" "$(<"$s/$1.out")" "$(<"$s/$1.err")"
}

tree before "$fixtures/before.scm"
tree record "$fixtures/before.scm"
"$lisp" ya-elab/fix-fresh.scm record "$s/before" "$s/record" t/fresh.scm
elaborate before
elaborate record
cmp "$s/before.mmb" "$s/record.mmb" || fail 'recording changes the MMB'

tree after "$fixtures/before.scm"
code=0
"$lisp" ya-elab/fix-fresh.scm fix "$s/record.err" "$s/after" t/fresh.scm >"$s/fix.out" || code=$?
[[ $code == 1 ]] || fail "fix: exit $code, not 1 for the calls left"
diff -u "$fixtures/fix.expect" "$s/fix.out" || fail 'the calls left are not as expected'
diff -u "$fixtures/after.scm" "$s/after/t/fresh.scm" || fail 'the source is not as expected'
elaborate after
cmp "$s/before.mmb" "$s/after.mmb" || fail 'another MMB without fresh'
mm0-c "$s/after.mmb" <ya-elab/tests/steps/logic.mm0 >"$s/mm0-c.log" 2>&1 || fail "mm0-c: exit $?" "$(<"$s/mm0-c.log")"
echo 'fresh: dummies named in the source, the same MMB; calls for a hand reported'
