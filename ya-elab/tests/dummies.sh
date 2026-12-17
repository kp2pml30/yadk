#!/usr/bin/env bash
# with-dummies of (core mm1): the MMB of named.scm, index included, is that of explicit.scm, whose
# terms have the dummies' names, on both stores, and mm0-c accepts it; the errors of bad.scm are
# tests/dummies/bad.expect's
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

code=0
(cd "$s/tree" && "$lisp" bad.scm check) >"$s/bad.out" 2>&1 || code=$?
[[ $code == 1 ]] || fail "bad.scm: exit $code" "$(<"$s/bad.out")"
diff "$t/bad.expect" "$s/bad.out" >&2 || fail "the report differs from $t/bad.expect"
echo 'dummies: names and order as in explicit terms, the same MMB on both stores, accepted by mm0-c; 15 errors as pinned'
