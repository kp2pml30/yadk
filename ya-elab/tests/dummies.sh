#!/usr/bin/env bash
# with-dummies of (core mm1): the MMB of named.scm, index included, is that of explicit.scm, whose
# terms have the dummies' names, on both stores, and mm0-c accepts it; the reports of bad.scm and
# sorts.scm are tests/dummies/*.expect's
# Usage: dummies.sh YA-LISP SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$2/dummies
cd "$(dirname "$0")/../.."
t=ya-elab/tests/dummies
mkdir -p "$s/tree"
ln -s "$PWD"/ya-elab/{core,mm0,out,tests} "$s/tree/"
cp "$t"/*.scm "$s/tree/"

fail() {
	printf 'dummies: %s\n' "$@" >&2
	exit 1
}

for run in named explicit; do
	for store in c ref; do
		"$lisp" "$s/tree/$run.scm" check --store $store --out "$s/$run-$store.mmb" >"$s/$run.log" 2>&1 || fail "$run:" "$(<"$s/$run.log")"
		cmp "$s/named-c.mmb" "$s/$run-$store.mmb" || fail "$run, store $store: another MMB"
	done
done
mm0-c "$s/named-c.mmb" <ya-elab/tests/steps/logic.mm0 >"$s/mm0-c.log" 2>&1 || fail "mm0-c: exit $?" "$(<"$s/mm0-c.log")"

for run in bad sorts; do
	code=0
	# a walk that misses the cycle of bad.scm does not end
	(cd "$s/tree" && timeout 120 "$lisp" $run.scm check) >"$s/$run.out" 2>&1 || code=$?
	[[ $code == 1 ]] || fail "$run.scm: exit $code" "$(<"$s/$run.out")"
	diff "$t/$run.expect" "$s/$run.out" >&2 || fail "the report differs from $t/$run.expect"
done

# generated defs: gendefs.scm is accepted by mm0-c; a dummy or bound binder free in the value but not in the type, or a dummy of a strict or free sort, is refused
(cd "$s/tree" && "$lisp" gendefs.scm check --out "$s/gendefs.mmb") >"$s/gendefs.log" 2>&1 || fail "gendefs:" "$(<"$s/gendefs.log")"
mm0-c "$s/gendefs.mmb" <"$t/gendefs.mm0" >"$s/gendefs.log" 2>&1 || fail "gendefs: mm0-c: exit $?" "$(<"$s/gendefs.log")"
: >"$s/gendefs.out"
for bad in "free_dummy () (wff ()) ((x set)) (el x x)" "strict_dummy () (wff ()) ((n nm)) (nmw n)" \
		"free_sort () (wff ()) ((o ord)) (al o (el o o))" "free_bound ((bound y set ())) (wff ()) () (el y y)" \
		"rdep_dummy () (wff (x)) ((x set)) (el x x)" "rdep_reg ((reg p wff ())) (wff (p)) () p"; do
	sed "s/^# BAD$/(generate F (λ (env m) '((pub (def $bad) #f))))/" "$t/gendefs.scm" >"$s/tree/gendefs-bad.scm"
	code=0
	(cd "$s/tree" && "$lisp" gendefs-bad.scm check) >>"$s/gendefs.out" 2>&1 || code=$?
	[[ $code == 1 ]] || fail "gendefs, $bad: exit $code" "$(<"$s/gendefs.out")"
done
diff "$t/gendefs.expect" "$s/gendefs.out" >&2 || fail "the report differs from $t/gendefs.expect"
echo 'dummies: names and order as in explicit terms, the same MMB on both stores, accepted by mm0-c; 20 errors as pinned; generated defs checked'
