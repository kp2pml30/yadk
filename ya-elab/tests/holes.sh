#!/usr/bin/env bash
# Holes (issue #7, I7.1): holes-unit.scm's reports in both error formats are pinned in
# tests/holes/*.expect; a holed proof writes no MMU, and a unit with one leaves no cache entry while
# the same unit proved is a hit on the second run
# Usage: holes.sh YA-LISP SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$2/holes
cd "$(dirname "$0")/../.."
mkdir -p "$s"

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

for mode in line sexp; do
	code=0
	"$lisp" ya-elab/holes-unit.scm check --errors "$mode" >"$s/$mode.out" 2>&1 || code=$?
	[[ $code == 1 ]] || fail "holes: $mode: exit $code" "$(<"$s/$mode.out")"
	diff ya-elab/tests/holes/$mode.expect "$s/$mode.out" >&2 || fail "holes: $mode: the report differs from tests/holes/$mode.expect"
done

echo stale >"$s/holes.mmu"
"$lisp" ya-elab/holes-unit.scm check --out "$s/holes.mmu" >"$s/out.out" 2>&1 && fail "holes: --out accepted holes"
[[ ! -e $s/holes.mmu ]] && grep -qx "out: $s/holes.mmu not written, 11 errors" "$s/out.out" ||
	fail "holes: --out left an MMU" "$(<"$s/out.out")"

mkdir -p "$s/tree/t"
ln -s "$PWD"/ya-elab/{core,mm0,out} "$s/tree/"
printf 'provable sort wff;\nterm t: wff;\naxiom ax: $ t $;\n' >"$s/tree/model.mm0"
printf '(import (core file) (core main) (prefix (t a) a:))\n(define P (proof-file "model.mm0"))\n(import-unit P a:F)\n(define main (proof-main P))\n' >"$s/tree/top.scm"
# unit: PROOF as the proof of th, a theorem of unit a
unit() {
	printf '(define-library (t a) (import (owl toplevel) (core file)) (export F) (begin (define F (unit "a")) (sort F wff provable) (term F t () wff) (axiom F ax () #"t") (theorem F th () #"t" (quote %s))))\n' "$1" >"$s/tree/t/a.scm"
}
# check PROOF WANT: 2 runs on 1 cache, the second's cache line WANT
check() {
	unit "$1"
	rm -rf "$s/cache"
	for run in 1 2; do
		"$lisp" "$s/tree/top.scm" check --cache "$s/cache" >"$s/cache$run.out" 2>&1 || true
	done
	grep -qx "cache: $2" "$s/cache2.out" || fail "holes: proof $1: not cache: $2" "$(<"$s/cache2.out")"
}
check '?' '0 hits, 1 misses'
grep -qxF $'\t? at root: t' "$s/cache2.out" || fail "holes: the unit's hole is not reported" "$(<"$s/cache2.out")"
[[ -z $(find "$s/cache" -path '*/elab/unit/*' -type f) ]] || fail "holes: a unit with a hole left a cache entry"
check 'ax' '1 hits, 0 misses'
echo "holes: 11 failing theorems reported as pinned in both formats; no MMU, no cache entry"
