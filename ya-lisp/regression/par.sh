#!/usr/bin/env bash
# par-map is map for YA_LISP_JOBS 1, 2 and 8, the lowest failing job's error wins, a nested
# par-map runs, a job's effect fails; with LISP, then under ASan and TSan. Run from ya-lisp/ with
# the seed image
set -euo pipefail

out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export YA_LISP_CACHE=

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# expect LISP JOBS MODE STATUS STDERR-PATTERN
expect() {
	local code=0 err
	err=$(YA_LISP_JOBS=$2 "$1" regression/par.scm "$3" 2>&1) || code=$?
	[[ $code == "$4" ]] || fail "par $3, $2 jobs: status $code, expected $4:" "$err"
	# shellcheck disable=SC2053
	[[ $err == $5 ]] || fail "par $3, $2 jobs: unexpected stderr:" "$err"
	printf '%s\n' "$err" >"$out/$3.$2"
}

check() {
	local lisp=$1
	for jobs in 1 2 8; do
		expect "$lisp" $jobs map 0 '(*'
		expect "$lisp" $jobs nested 0 '((0 0 0 0 0) *'
		expect "$lisp" $jobs empty 0 '()'
		for _ in 1 2 3; do
			expect "$lisp" $jobs error 1 'error: job failed: 5 '"'"'sym "str"'
		done
		expect "$lisp" $jobs vm-error 1 'error: car on non-pair 7'
	done
	for mode in map nested; do
		cmp "$out/$mode.1" "$out/$mode.2"
		cmp "$out/$mode.1" "$out/$mode.8"
	done
	for jobs in 2 8; do
		expect "$lisp" $jobs effect 1 'error: par-map: a system call in a job: 4'
	done
}

check "$(realpath "$1")"
for san in address thread; do
	cc -std=c23 -O1 -g -fsanitize=$san -DYA_IMAGE='"../fasl/init.fasl"' -o "$out/vm-$san" c/*.c
	check "$out/vm-$san"
done
echo "par: OK"
