#!/usr/bin/env bash
# Cost of the evaluator per run FAMILY:N of bench/FAMILYN.scm: inc, nat_inc (2^N - 1) = 2^N (N
# recursive calls, track E's export over tests/pilot); dbl, nat_dbl on N B1-nodes (1 call on a literal N deep, over
# tests/fns; past 8192 nodes the literal is named by defs of 1024 nodes each); cdbl, track C's dbl
# on N (N recursive calls, over tests/crec); isqrt, track E's isqrt (2^N - 1) = 2^(N/2) - 1, N even
# (over tests/pilot); tmpl:0, tests/tmpl (frontend templates over E's cc/full/fe/tmpl), per call; pad,
# E's list_take_pad Nil 2^N Z (2^N recursive calls, over bench/padbase), per call. The
# steps of ya-prove run by hand to keep the MMB; the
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
# KEEP set: the runs' MMBs stay in the scratch dir, named on stderr
if [[ -n ${KEEP:-} ]]; then echo "bench: kept in $s" >&2; else trap 'rm -rf -- "$s"' EXIT; fi

calc() { awk "BEGIN { print $1 }"; }

source "$d/bench/lits.sh"

# base_of FAMILY: the unit the runs are measured over; unit_of FAMILY N: the run's unit
base_of() { case $1 in inc) echo $d/tests/pilot ;; dbl) echo $d/tests/fns ;; cdbl) echo $d/tests/crec ;; isqrt) echo $d/tests/pilot ;; tmpl) echo work/SX/cc/full/fe/tmpl ;; pad) echo $d/bench/padbase ;; esac; }
unit_of() { case $1 in tmpl) echo $d/tests/tmpl ;; *) echo $d/bench/$1$2 ;; esac; }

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

printf '%10s %10s %12s %10s %8s %12s %14s %10s\n' run elab_s mmb_bytes check_s calls bytes/N no-index/N ms/N
primed=
for item in "$@"; do
	f=${item%%:*} k=${item#*:} b=$(base_of "$f")
	if [[ $primed != "$f" ]]; then
		rm -rf -- "$s/base-cache" && mkdir -p "$s/base-cache"
		YA_ELAB_CACHE=$s/base-cache "$prove" "$b.scm" "$b.mm0" >/dev/null
		run "$b.scm" "$b.mm0" "$s/base"
		base=$(stat -c %s "$s/base/proof.mmb") base_e=$(cat "$s/base/elab") base_c=$(cat "$s/base/check")
		base_x=$(stat -c %s "$s/base/stripped.mmb") primed=$f
	fi
	goal "$f" "$k" >"$s/$f$k.mm0"
	run "$(unit_of "$f" "$k").scm" "$s/$f$k.mm0" "$s/r$f$k" || { printf '%10s rejected\n' "$item"; continue; }
	bytes=$(($(stat -c %s "$s/r$f$k/proof.mmb") - base)) stripped=$(($(stat -c %s "$s/r$f$k/stripped.mmb") - base_x))
	e=$(calc "$(cat "$s/r$f$k/elab") - $base_e") c=$(calc "$(cat "$s/r$f$k/check") - $base_c")
	# the evaluator's call theorems PREFIX_cN, named in the MMB's index; N 0 is per call
	calls=$(strings -n 4 "$s/r$f$k/proof.mmb" | grep -cE '^ev[a-z]_c[0-9]+$' || true) n=$k
	[[ $f != pad ]] || n=$((1 << k))
	((n > 0)) || n=$((calls > 0 ? calls : 1))
	printf '%10s %10.2f %12s %10.3f %8s %12s %14s %10.2f\n' "$item" "$e" "$bytes" "$c" "$calls" $((bytes / n)) $((stripped / n)) "$(calc "1000 * $e / $n")"
done
