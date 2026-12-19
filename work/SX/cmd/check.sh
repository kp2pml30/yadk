#!/usr/bin/env bash
# The gate of `ya-prove sx`: each case's output file, read back from the theorem mm0-c accepted, is the
# expected one; then the negative controls, each refused for its reason with no output written: the
# claim states another value than the run (out), the evaluator claims a wrong value under the honest
# proof (result), the run's octets differ from the theorem's (differ), the theorem is about another
# input (input), the kept MMB judged against a
# joined .mm0 whose theorem states another value (spec) or 1 of whose pieces is another (piece), and the
# pruned pair with an axiom dropped, added or weakened (ax-*). YA_PROVE is the ya-prove to run, else the
# flake's; the times and sizes of each run go to the log of the case in the scratch directory
set -euo pipefail
cd "$(dirname "$0")/../../.."
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
t=work/SX/cmd
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() { echo "FAIL: $*" >&2; exit 1; }

# case NAME RUNNER INPUT EXPECTED: the output of RUNNER on the text INPUT is the text EXPECTED
case_() {
	printf '%s\n' "$3" >"$s/$1.in"
	"$prove" sx "$2" "$s/$1.in" "$s/$1.out" --keep "$s/$1" >"$s/$1.log" 2>&1 || { cat "$s/$1.log" >&2; fail "$1"; }
	[[ $(<"$s/$1.out") == "$4" ]] || fail "$1: $(<"$s/$1.out"), not $4"
	echo "ok: $1"
}
case_ demo "$t/demo.scm" 20 5
case_ demo-zero "$t/demo.scm" 0 0
case_ demo-big "$t/demo.scm" 1000003 250000
# a result 298 deep, stated in pieces sx_cmd_oK
case_ demo-deep "$t/demo.scm" "$(python3 -c 'print(2**300 + 5)')" "$(python3 -c 'print((2**300 + 5) // 4)')"
grep -q '^def sx_cmd_o3: ' "$s/demo-deep/joined.mm0" || fail "demo-deep: not in pieces"
# the pilot: isqrt by structural recursion, exported by track E
case_ sqrt "$t/sqrt.scm" 998001 "(Some 999)"
case_ sqrt-none "$t/sqrt.scm" 1000003 None

# rejected NAME REASON COMMAND ...: COMMAND fails, its output has REASON and no output file is written
rejected() {
	local name=$1 reason=$2
	shift 2
	if "$@" >"$s/$name.log" 2>&1; then fail "control $name accepted"; fi
	grep -qF -- "$reason" "$s/$name.log" || { cat "$s/$name.log" >&2; fail "control $name rejected for another reason"; }
	[[ ! -e $s/$name.out ]] || fail "control $name wrote its output"
	echo "ok: control $name rejected"
}
rejected out 'error[statement] in sx_cmd_result' "$prove" sx "$t/demo.scm" "$s/demo.in" "$s/out.out" --control out
rejected result 'error[unify] in sx_cmd_result' "$prove" sx "$t/demo.scm" "$s/demo.in" "$s/result.out" --control result
rejected differ "the theorem's output differs from the run's" "$prove" sx "$t/demo.scm" "$s/demo.in" "$s/differ.out" --control differ
printf '998001\n' >"$s/sqrt.in"
rejected sqrt-out 'error[statement] in sx_cmd_result' "$prove" sx "$t/sqrt.scm" "$s/sqrt.in" "$s/sqrt-out.out" --control out
rejected input "the theorem's arguments are not the values of" "$prove" sx "$t/demo.scm" "$s/demo.in" "$s/input.out" --control input
mm0c=$(nix build --no-link --print-out-paths .#mm0-c)/bin/mm0-c
sed 's|^\(theorem sx_cmd_result: .*\) = .* \$;$|\1 = sx_B0 (sx_B1 sx_Z) $;|' "$s/demo/joined.mm0" >"$s/spec.mm0"
! cmp -s "$s/demo/joined.mm0" "$s/spec.mm0" || fail "spec control unchanged"
rejected spec 'at sx_cmd_result: expression mismatch' "$mm0c" "$s/demo/proof.mmb" <"$s/spec.mm0"
# a piece of the result one bit off
sed '/^def sx_cmd_o0: /s/sx_B0 (/sx_B1 (/' "$s/demo-deep/joined.mm0" >"$s/piece.mm0"
! cmp -s "$s/demo-deep/joined.mm0" "$s/piece.mm0" || fail "piece control unchanged"
rejected piece 'sx_cmd_o0' "$mm0c" "$s/demo-deep/proof.mmb" <"$s/piece.mm0"
# the pruned pair's axiom list tampered: 1 dropped, 1 added, 1 weakened
[[ $(wc -c <"$s/sqrt/joined.mm0") -lt $(wc -c <"$s/sqrt/full.mm0") ]] || fail "sqrt: not pruned"
grep -q '^axiom ax_mp (ph ps: wff): \$ ph \$ > \$ ph -> ps \$ > \$ ps \$;$' "$s/sqrt/joined.mm0" || fail "sqrt: no ax_mp to tamper"
sed '/^axiom ax_mp /d' "$s/sqrt/joined.mm0" >"$s/ax-drop.mm0"
rejected ax-drop 'at ax_mp: expecting a theorem' "$mm0c" "$s/sqrt/proof.mmb" <"$s/ax-drop.mm0"
sed 's/^\(axiom ax_mp .*\)$/\1\naxiom ax_extra (ph: wff): $ ph $;/' "$s/sqrt/joined.mm0" >"$s/ax-add.mm0"
rejected ax-add 'expecting an axiom' "$mm0c" "$s/sqrt/proof.mmb" <"$s/ax-add.mm0"
sed 's/^axiom ax_mp (ph ps: wff): \$ ph \$ > /axiom ax_mp (ph ps: wff): /' "$s/sqrt/joined.mm0" >"$s/ax-weak.mm0"
rejected ax-weak 'at ax_mp: hypothesis number mismatch' "$mm0c" "$s/sqrt/proof.mmb" <"$s/ax-weak.mm0"
echo OK
