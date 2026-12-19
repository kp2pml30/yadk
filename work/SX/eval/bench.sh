#!/usr/bin/env bash
# Cost of the evaluator per run FAMILY:N of bench/FAMILYN.scm: inc, nat_inc (2^N - 1) = 2^N (N
# recursive calls, over tests/recax); dbl, nat_dbl on N B1-nodes (1 call on a literal N deep, over
# tests/fns; past 8192 nodes the literal is named by defs of 1024 nodes each); cdbl, track C's dbl
# on N (N recursive calls, over tests/crec). The steps of ya-prove run by hand to keep the MMB; the
# result cache primed once per family with its base unit, copied per run so that only the bench unit
# is elaborated. Prints per run:
# elaboration seconds, MMB bytes over the base, mm0-c seconds (best of 3), and per N those bytes, those
# without the MMB index, and the elaboration milliseconds.
# YA_PROVE as in check.sh; bench.sh [FAMILY:N ...], default inc:8 inc:64 inc:512
set -euo pipefail
cd "$(dirname "$0")/../../.."
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
eval "$(grep -E '^(export PATH|runtime|libraries)=' "$prove")"
export RUST_MIN_STACK=67108864
(($#)) || set -- inc:8 inc:64 inc:512
d=work/SX/eval
s=$(mktemp -d /var/tmp/sx-eval-bench.XXXXXX)
trap 'rm -rf -- "$s"' EXIT

calc() { awk "BEGIN { print $1 }"; }

# nest HEAD N LEAF: HEAD (HEAD (.. LEAF)), N deep
nest() { awk -v h="$1" -v n="$2" -v l="$3" 'BEGIN { for (i = 0; i < n; i++) printf "%s (", h; printf "%s", l; for (i = 0; i < n; i++) printf ")" }'; }

# goal FAMILY N: the .mm0 of bench/FAMILYN
goal() {
	case $1 in
	inc) printf 'import "%s";\ntheorem inc%s: $ nat_inc (%s) = %s $;\n' "$PWD/$d/tests/recax.mm0" "$2" "$(nest sx_B1 "$2" sx_Z)" \
		"$(nest sx_B0 "$2" 'sx_B1 sx_Z')" ;;
	dbl) local x n=$2 c=1024 i prev=sx_Z
		printf 'import "%s";\n' "$PWD/$d/tests/fns.mm0"
		if ((n <= 8192)); then
			x=$(nest sx_B1 "$n" sx_Z)
		else
			# defs dbl_cI of bench/lits.scm: the first takes the rest, the others c nodes each
			for ((i = 1; n > 0; i++)); do
				local m=$((i == 1 ? $2 - c * (($2 - 1) / c) : c))
				printf 'def dbl_c%s: class = $ %s $;\n' "$i" "$(nest sx_B1 "$m" "$prev")"
				prev=dbl_c$i n=$((n - m))
			done
			x=$prev
		fi
		printf 'theorem dbl%s: $ nat_dbl (%s) = sx_B0 (%s) $;\n' "$2" "$x" "$x" ;;
	cdbl) printf 'import "%s";\ntheorem cdbl%s: $ dbl (%s) = %s $;\n' "$PWD/$d/tests/crec.mm0" "$2" "$(nest ms "$2" mz)" \
		"$(nest ms $(($2 * 2)) mz)" ;;
	esac
}

base_of() { case $1 in inc) echo recax ;; dbl) echo fns ;; cdbl) echo crec ;; esac; }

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
	# set -e does not hold under the caller's ||
	ya-elab "${roots[@]}" "${layout[0]}" check --base "${layout[1]}" --out "$out/proof.mmb" --cache "$s/cache" >"$out/report" ||
		{ tail -c 300 "$out/report" >&2; return 1; }
	t1=$(date +%s.%N)
	ya-elab "$runtime/mm0-join.scm" "$model" "$out/joined.mm0" || return 1
	calc "$t1 - $t0" >"$out/elab"
	local best=1e9 i
	for i in 1 2 3; do
		t1=$(date +%s.%N)
		# a rejection may print the statement, so the log is cut
		mm0-c "$out/proof.mmb" <"$out/joined.mm0" 2>&1 | head -c 100000 >"$out/c.log" || { head -c 300 "$out/c.log" >&2; return 1; }
		t2=$(date +%s.%N)
		best=$(awk "BEGIN { d = $t2 - $t1; print (d < $best) ? d : $best }")
	done
	echo "$best" >"$out/check"
	python3 ya-elab/strip-mmb.py "$out/proof.mmb" "$out/stripped.mmb"
}

printf '%10s %10s %12s %10s %12s %14s %10s\n' run elab_s mmb_bytes check_s bytes/N no-index/N ms/N
primed=
for item in "$@"; do
	f=${item%%:*} k=${item#*:} b=$(base_of "$f")
	if [[ $primed != "$f" ]]; then
		rm -rf -- "$s/base-cache" && mkdir -p "$s/base-cache"
		YA_ELAB_CACHE=$s/base-cache "$prove" "$d/tests/$b.scm" "$d/tests/$b.mm0" >/dev/null
		run "$d/tests/$b.scm" "$d/tests/$b.mm0" "$s/base"
		base=$(stat -c %s "$s/base/proof.mmb") base_e=$(cat "$s/base/elab") base_c=$(cat "$s/base/check")
		base_x=$(stat -c %s "$s/base/stripped.mmb") primed=$f
	fi
	goal "$f" "$k" >"$s/$f$k.mm0"
	run "$d/bench/$f$k.scm" "$s/$f$k.mm0" "$s/r$f$k" || { printf '%10s rejected\n' "$item"; continue; }
	bytes=$(($(stat -c %s "$s/r$f$k/proof.mmb") - base)) stripped=$(($(stat -c %s "$s/r$f$k/stripped.mmb") - base_x))
	e=$(calc "$(cat "$s/r$f$k/elab") - $base_e") c=$(calc "$(cat "$s/r$f$k/check") - $base_c")
	printf '%10s %10.2f %12s %10.3f %12s %14s %10.2f\n' "$item" "$e" "$bytes" "$c" $((bytes / k)) $((stripped / k)) "$(calc "1000 * $e / $k")"
done
