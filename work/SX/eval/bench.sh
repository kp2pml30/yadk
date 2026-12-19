#!/usr/bin/env bash
# Cost of the evaluator per size K of bench/incK (nat_inc (2^K - 1) = 2^K, K recursive calls): the
# steps of ya-prove run by hand to keep the MMB; the result cache primed once with the imports only,
# copied per run so that only the bench unit is elaborated. Prints per K: elaboration seconds, MMB
# bytes over the base (the imports' declarations alone), mm0-c seconds (best of 3), and per call
# those bytes, those without the MMB index, and the elaboration milliseconds.
# YA_PROVE as in check.sh; bench.sh [K ...], default 8 64 512
set -euo pipefail
cd "$(dirname "$0")/../../.."
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
eval "$(grep -E '^(export PATH|runtime|libraries)=' "$prove")"
export RUST_MIN_STACK=67108864
(($#)) || set -- 8 64 512
d=work/SX/eval
s=$(mktemp -d /var/tmp/sx-eval-bench.XXXXXX)
trap 'rm -rf -- "$s"' EXIT

calc() { awk "BEGIN { print $1 }"; }

# run PROOF MODEL OUT: elaborate on a copy of the primed cache, judge with mm0-c; OUT/elab, OUT/check seconds
run() {
	local proof model out=$3
	proof=$(realpath -e -- "$1") model=$(realpath -e -- "$2")
	mkdir -p "$out"
	rm -rf -- "$s/cache" && cp -r "$s/base-cache" "$s/cache"
	python3 "$runtime/prove-input.py" "$proof" "$model" "$out" "$runtime" "$s/cache" >"$out/layout"
	mapfile -d '' -t layout <"$out/layout"
	local roots=(-I "$libraries") dir
	for dir in "${layout[@]:2}"; do roots+=(-I "$dir"); done
	local t0 t1 t2
	t0=$(date +%s.%N)
	ya-elab "${roots[@]}" "${layout[0]}" check --base "${layout[1]}" --out "$out/proof.mmb" --cache "$s/cache" >"$out/report"
	t1=$(date +%s.%N)
	ya-elab "$runtime/mm0-join.scm" "$model" "$out/joined.mm0"
	calc "$t1 - $t0" >"$out/elab"
	local best=1e9 i
	for i in 1 2 3; do
		t1=$(date +%s.%N)
		mm0-c "$out/proof.mmb" <"$out/joined.mm0"
		t2=$(date +%s.%N)
		best=$(awk "BEGIN { d = $t2 - $t1; print (d < $best) ? d : $best }")
	done
	echo "$best" >"$out/check"
	python3 ya-elab/strip-mmb.py "$out/proof.mmb" "$out/stripped.mmb"
}

mkdir -p "$s/base-cache"
YA_ELAB_CACHE=$s/base-cache "$prove" "$d/tests/recax.scm" "$d/tests/recax.mm0" >/dev/null
run "$d/tests/recax.scm" "$d/tests/recax.mm0" "$s/base"
base=$(stat -c %s "$s/base/proof.mmb") base_e=$(cat "$s/base/elab") base_c=$(cat "$s/base/check")
base_x=$(stat -c %s "$s/base/stripped.mmb")
echo "base: elab ${base_e} s, check ${base_c} s, $base MMB bytes; the columns below are over the base"
printf '%6s %10s %12s %10s %12s %14s %10s\n' K elab_s mmb_bytes check_s bytes/call no-index/call ms/call
for k in "$@"; do
	lhs=sx_Z rhs='sx_B1 sx_Z'
	for ((i = 0; i < k; i++)); do lhs="sx_B1 ($lhs)" rhs="sx_B0 ($rhs)"; done
	printf 'import "%s";\ntheorem inc%s: $ nat_inc (%s) = %s $;\n' "$PWD/$d/tests/recax.mm0" "$k" "$lhs" "$rhs" >"$s/inc$k.mm0"
	run "$d/bench/inc$k.scm" "$s/inc$k.mm0" "$s/r$k"
	bytes=$(($(stat -c %s "$s/r$k/proof.mmb") - base)) stripped=$(($(stat -c %s "$s/r$k/stripped.mmb") - base_x))
	e=$(calc "$(cat "$s/r$k/elab") - $base_e") c=$(calc "$(cat "$s/r$k/check") - $base_c")
	printf '%6s %10.2f %12s %10.3f %12s %14s %10.1f\n' "$k" "$e" "$bytes" "$c" $((bytes / k)) $((stripped / k)) "$(calc "1000 * $e / $k")"
done
