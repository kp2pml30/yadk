#!/usr/bin/env bash
# Inspect the failing unit's VM before vm_free, including a thrown error rather than an outcome
set -euo pipefail
cd "$(dirname "$0")/../.."
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
export YA_LISP_JOBS=1
cc -std=c23 -O2 -DYA_LISP_NO_MAIN -DYA_IMAGE='"../fasl/init.fasl"' bootstrap/lisp/c/*.c ya-elab/store/lifetime.c -o "$s/check"
"$s/check" ya-elab/core-reject.scm check --only dv_refine
for lib in core mm0 out; do ln -s "$PWD/ya-elab/$lib" "$s/$lib"; done
for body in '(error "generator failed")' '(car 1)' '42'; do
	printf '%s\n' '(import (core file) (core main))' '(define P (proof-file "core/reject.mm0"))' \
		"(generate P (λ (env param) $body))" '(define main (proof-main P))' >"$s/unit.scm"
	"$s/check" "$s/unit.scm" check
done
