#!/usr/bin/env bash
# par-map is map for YA_LISP_JOBS 1, 2 and 8, the lowest failing job's error wins, a nested
# par-map runs, a job's effect fails, par-try gives the results of the other jobs, par-dag is sequential evaluation and refuses a cycle, an unknown
# dependency and a key twice; with LISP, then under ASan and TSan. Run from bootstrap/lisp/ with
# the seed image
set -euo pipefail

out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export YA_LISP_CACHE=

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# expect LISP JOBS MODE STATUS STDERR-PATTERN, MODE of regression/par.scm or, as dag-MODE, of
# regression/par-dag.scm
expect() {
	local code=0 err script=regression/par.scm mode=$3
	[[ $mode != dag-* ]] || { script=regression/par-dag.scm mode=${mode#dag-}; }
	err=$(YA_LISP_JOBS=$2 "$1" $script "$mode" 2>&1) || code=$?
	[[ $code == "$4" ]] || fail "par $3, $2 jobs: status $code, expected $4:" "$err"
	# shellcheck disable=SC2053
	[[ $err == $5 ]] || fail "par $3, $2 jobs: unexpected stderr:" "$err"
	printf '%s\n' "$err" >"$out/$3.$2"
}

check() {
	local lisp=$1
	for jobs in 1 2 8; do
		expect "$lisp" $jobs map 0 '(*'
		expect "$lisp" $jobs store 0 '(0 1 * 39)'
		expect "$lisp" $jobs nested 0 '((0 0 0 0 0) *'
		expect "$lisp" $jobs empty 0 '()'
		for _ in 1 2 3; do
			expect "$lisp" $jobs error 1 'error: job failed: 5 '"'"'sym "str"'
		done
		expect "$lisp" $jobs vm-error 1 'error: car on non-pair 7'
		expect "$lisp" $jobs try 0 '(#false #false (#false) (3) #false #false (#false) (7))'
		# par-dag against sequential evaluation, in par-dag.scm
		for mode in diamond chain wide all shared saved; do
			expect "$lisp" $jobs dag-$mode 0 '(*'
		done
		expect "$lisp" $jobs dag-share-error 1 "error: share failed: 'b"
		expect "$lisp" $jobs dag-save-fs 1 "error: par-dag: not an fs value: 'fs"
		expect "$lisp" $jobs dag-empty 0 '()'
		expect "$lisp" $jobs dag-cycle 1 "error: par-dag: a cycle through 'a"
		expect "$lisp" $jobs dag-unknown 1 "error: par-dag: an unknown dependency 'z"
		expect "$lisp" $jobs dag-twice 1 "error: par-dag: a key twice 'a"
		for _ in 1 2 3; do
			expect "$lisp" $jobs dag-error 1 "error: node failed: '(\"w\" 3)"
		done
	done
	for mode in map nested dag-diamond dag-chain dag-wide dag-all dag-shared; do
		cmp "$out/$mode.1" "$out/$mode.2"
		cmp "$out/$mode.1" "$out/$mode.8"
	done
	for jobs in 1 2 8; do
		expect "$lisp" $jobs captured-store 1 'error: image-encode: a worker closure captures userdata: *'
		expect "$lisp" $jobs effect 1 'error: par-map: a system call in a job: 4'
	done
	expect "$lisp" 1 digest 0 '(#true #true #false #false #false #false #false)'
	expect "$lisp" 1 digest-store 1 'error: image-digest: captures userdata, or points to a newer object: *'
}

check "$(realpath "$1")"
expect "$(realpath "$1")" 1 store-budget 0 ''
expect "$(realpath "$1")" 8 big 0 '(0 1 2 3)'
for san in address thread; do
	cc -std=c23 -O1 -g -fsanitize=$san -DYA_IMAGE='"../fasl/init.fasl"' -o "$out/vm-$san" c/*.c
	check "$out/vm-$san"
done
echo "par: OK"
