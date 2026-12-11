#!/usr/bin/env bash
set -euo pipefail
lisp=$(realpath "$1")
s=$2
mkdir -p "$s/t"
ln -s "$PWD"/ya-elab/{core,mm0,out} "$s/"
printf 'provable sort wff;\n' >"$s/model.mm0"
printf '(define-library (t a) (import (owl toplevel) (core file)) (export F) (begin (define F (unit "a")) (sort F wff provable)))\n' >"$s/t/a.scm"
printf '(import (core file) (prefix (t a) a:))\n(define P (proof-file "model.mm0"))\n(import-unit P a:F)\n(define main (proof-main P))\n' >"$s/top.scm"
for run in cold warm; do
	"$lisp" "$s/top.scm" check --cache "$s/cache" --out "$s/$run.mmu" >"$s/$run.log"
done
grep -Fx 'cache: 1 hits, 0 misses' "$s/warm.log"
cmp "$s/cold.mmu" "$s/warm.mmu"
