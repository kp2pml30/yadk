#!/usr/bin/env bash
# Calls whose arguments are random picks of the parameters, repeated and in any order, of literals and
# of closure variables, to a known procedure and to one in a parameter: each returns its arguments,
# which must be what the picks say. Seeded, so a failure reproduces; usage: call-moves.sh [YA-LISP [SEED]]
set -euo pipefail

lisp=$(realpath "${1:-$(command -v ya-lisp)}")
RANDOM=${2:-7}
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# pick M: a random parameter p0..pM-1, closure variable c0 or c1, or literal; its value in $value
pick() {
	local r=$((RANDOM % 10))
	if ((r < 6)); then
		r=$((RANDOM % $1)) arg=p$r value=$((r + 1))
	elif ((r < 8)); then
		r=$((RANDOM % 2)) arg=c$r value=$((r + 100))
	else
		r=$((RANDOM % 50)) arg=$((r + 1000)) value=$((r + 1000))
	fi
}

{
	printf '(import (owl toplevel))\n(define (g . xs) xs)\n'
	calls=()
	for k in $(seq 0 299); do
		m=$((RANDOM % 8 + 1)) n=$((RANDOM % 40 + 1)) params='' actuals='' args='' want=''
		for i in $(seq 0 $((m - 1))); do params+=" p$i" actuals+=" $((i + 1))"; done
		for _ in $(seq 1 $n); do pick $m; args+=" $arg" want+=" $value"; done
		case $((k % 3)) in
		0)
			# the parameters where they came in, the argument registers, so the moves have cycles
			printf '(define (f%d%s) (let ((c0 100) (c1 101)) (g%s)))\n' $k "$params" "$args"
			calls+=("(f$k$actuals)") ;;
		1)
			# the callee in a parameter, a register the moves must keep
			printf '(define (f%d h%s) (let ((c0 100) (c1 101)) (h%s)))\n' $k "$params" "$args"
			calls+=("(f$k g$actuals)") ;;
		2)
			# all of them closure variables
			printf '(define (f%d%s) (let ((c0 100) (c1 101)) ((λ () (g%s)))))\n' $k "$params" "$args"
			calls+=("(f$k$actuals)") ;;
		esac
		printf '(%s)\n' "${want# }" >>"$scratch/want"
	done
	printf '(define (main sys)\n'
	printf '  (debug-print %s)\n' "${calls[@]}"
	printf '  0)\n'
} >"$scratch/moves.scm"

timeout 120 "$lisp" "$scratch/moves.scm" >"$scratch/got" 2>&1 || fail "call-moves: exit $?" "$(head -c 2000 "$scratch/got")"
diff "$scratch/want" "$scratch/got" >&2 || fail "call-moves: a call's arguments differ from its picks (seed ${2:-7})"
echo "call moves OK: 300 random calls"
