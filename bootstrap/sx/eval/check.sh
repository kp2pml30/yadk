#!/usr/bin/env bash
# The evaluator's gate: test/basic, test/nest, test/closed (a closed shape), test/reuse, test/names (helpers named by content), test/crec (track C's generated functions),
# test/pilot and rec (track E's export, Nat and lists and options of it), types (facts as goals) proved by ya-prove, types-auto in bounded time
# (mm0-c judges the MMB) on ZFC alone, then a literal of 9000 nodes in parts and E's list_take_pad on 64 (its calls in
# batches), then the negative controls, each rejected
# for its reason. ya-elab rejects a wrong value in the .mm0, the honest proof under a wrong claimed
# value (test/bad-result), a goal whose expected value is wrong (test/bad-claim), a false fact (test/bad-fact); mm0-c rejects a
# wrong value in the joined .mm0 or 1 part of the literal edited under the honest MMB, and the MMB
# with 1 step of a helper, or the middle one of a batch, citing another theorem (mmb-swap.py).
# YA_PROVE is the ya-prove to run, else the flake's
set -euo pipefail
cd "$(dirname "$0")/../../.."
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
t=bootstrap/sx/eval/test
# the units of the compiler's export
x=bootstrap/sx-compiler/eval-test
# unit NAME: the path of a test unit, no extension
unit() { case $1 in rec | types | types-auto) echo "$x/$1" ;; *) echo "$t/$1" ;; esac; }
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

for u in basic nest closed rec reuse names crec pilot types; do
	"$prove" "$(unit "$u").scm" "$(unit "$u").mm0" --allow elab/hello/primitives.allow >"$s/$u" 2>&1 || { cat "$s/$u" >&2; echo "FAIL: $u" >&2; exit 1; }
	echo "ok: $u"
done
# the intros' index: types-auto in 200 s (22 s; over 10 min when rules fitting any fact came in their order)
timeout 200 "$prove" "$(unit types-auto).scm" "$(unit types-auto).mm0" --allow elab/hello/primitives.allow >"$s/types-auto" 2>&1 ||
	{ cat "$s/types-auto" >&2; echo "FAIL: types-auto (a timeout is status 124: $?)" >&2; exit 1; }
echo "ok: types-auto"

# rejected NAME REASON COMMAND ...: COMMAND fails and its output has REASON
rejected() {
	local name=$1 reason=$2
	shift 2
	if "$@" >"$s/$name" 2>&1; then
		echo "FAIL: control $name accepted" >&2
		exit 1
	fi
	grep -qF -- "$reason" "$s/$name" || { head -c 4000 "$s/$name" >&2; echo "FAIL: control $name rejected for another reason" >&2; exit 1; }
	echo "ok: control $name rejected"
}

sed "s|import \"fns.mm0\"|import \"$PWD/$t/fns.mm0\"|; s|= sx_B0 (sx_B1 sx_Z) \\$;|= sx_B1 (sx_B1 sx_Z) \$;|" "$t/basic.mm0" >"$s/basic.mm0"
! cmp -s "$t/basic.mm0" "$s/basic.mm0" || { echo "FAIL: spec control unchanged" >&2; exit 1; }
rejected spec 'error[statement] in ev_dbl' "$prove" "$t/basic.scm" "$s/basic.mm0"
rejected result 'error[unify] in ev_dbl' "$prove" "$t/bad-result.scm" "$t/bad.mm0"
rejected claim "sx-eval: 'ev_dbl" "$prove" "$t/bad-claim.scm" "$t/bad.mm0"
rejected fact "sx-eval: no proof of the fact" "$prove" "$t/bad-fact.scm" "$t/bad-fact.mm0"

eval "$(grep -E '^(export PATH|runtime|libraries)=' "$prove")"
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")

# mmb UNIT [PROOF MODEL]: $s/UNIT.mmb as ya-prove writes it, $s/UNIT.joined.mm0, accepted by mm0-c;
# PROOF and MODEL default to those of unit UNIT
mmb() {
	local proof=${2:-$PWD/$(unit "$1").scm} model=${3:-$PWD/$(unit "$1").mm0}
	mkdir -p "$s/in.$1"
	python3 "$runtime/prove-input.py" "$proof" "$model" "$s/in.$1" "$runtime" "$cache" >"$s/in.$1/layout"
	mapfile -d '' -t layout <"$s/in.$1/layout"
	local roots=(-I "$libraries") dir
	for dir in "${layout[@]:2}"; do roots+=(-I "$dir"); done
	ya-elab "${roots[@]}" "${layout[0]}" check --base "${layout[1]}" --out "$s/$1.mmb" --cache "$cache" >/dev/null
	ya-elab "$runtime/mm0-join.scm" "$model" "$s/$1.joined.mm0"
	mm0-c "$s/$1.mmb" <"$s/$1.joined.mm0" >"$s/$1.c" 2>&1 || { cat "$s/$1.c" >&2; echo "FAIL: mm0-c rejects the MMB of $1" >&2; exit 1; }
}

# step NAME UNIT PREFIX FROM TO: the MMB of UNIT with the first helper PREFIX.. that cites FROM citing
# TO instead, rejected by mm0-c at that helper
step() {
	local helper
	helper=$(python3 -I -B bootstrap/sx/eval/mmb-swap.py "$s/$2.mmb" "$s/bad.mmb" "${@:3}") ||
		{ echo "FAIL: control $1: no helper $3.. cites $4" >&2; exit 1; }
	rejected "$1" "at $helper:" mm0-c "$s/bad.mmb" <"$s/$2.joined.mm0"
}

mmb basic
mmb rec
step if basic evb_s sxe_ifF sxe_ifT
step ne basic evb_ sxe_neCar sxe_neCdr
step lemma basic evb_s sym_Z_ne_B1 sym_Z_ne_B0
step rec-if rec evr_s sxe_ifT sxe_ifF
step rec-eq rec evr_ list_nth_or__rc_eq list_take__rc_eq
step rec-fact rec evr_ sxe_okSet sxe_okSized
mmb crec
step crec-if crec evc_ sxe_ifT sxe_ifF
step crec-eq crec evc_ dbl_eqst run_eqst
step crec-ne crec evc_ pPeano1 ws_prNe
mmb pilot
step pilot-if pilot evp_ sxe_ifT sxe_ifF
step pilot-eq pilot evp_ nat_inc_eq nat_add_eq
for u in basic rec crec pilot; do
	case $u in basic) goal=ev_dbl w=sx_B1 ;; rec) goal=ev_nth w=sx_Some ;; crec) goal=ev_dbl2 w=ms ;; pilot) goal=ev_isqrt w=sx_B1 ;; esac
	awk -v g="theorem $goal:" -v w="$w" 'index($0, g) == 1 { sub(/ = /, " = " w " ("); sub(/ \$;$/, ") $;") } { print }' \
		"$s/$u.joined.mm0" >"$s/$u.spec.mm0"
	! cmp -s "$s/$u.joined.mm0" "$s/$u.spec.mm0" || { echo "FAIL: control $u-spec unchanged" >&2; exit 1; }
	rejected "$u-spec" "at $goal: " mm0-c "$s/$u.mmb" <"$s/$u.spec.mm0"
done

# a literal of 9000 nodes, named in parts of 1024 by defs (bench/lits.scm); its claim and 1 part edited
d=bootstrap/sx/eval
source "$d/bench/lits.sh"
goal dbl 9000 >"$s/dbl9000.mm0"
mmb dbl9000 "$PWD/$d/bench/dbl9000.scm" "$s/dbl9000.mm0"
echo "ok: dbl9000"
awk 'index($0, "theorem dbl9000:") == 1 { sub(/= sx_B0 \(/, "= sx_B1 (") } { print }' "$s/dbl9000.joined.mm0" >"$s/deep.spec.mm0"
awk 'index($0, "def dbl_c5:") == 1 { sub(/sx_B1 \(sx_B1/, "sx_B1 (sx_B0") } { print }' "$s/dbl9000.joined.mm0" >"$s/deep.part.mm0"
for c in spec part; do
	! cmp -s "$s/dbl9000.joined.mm0" "$s/deep.$c.mm0" || { echo "FAIL: control deep-$c unchanged" >&2; exit 1; }
done
rejected deep-spec "at dbl9000: unify failure" mm0-c "$s/dbl9000.mmb" <"$s/deep.spec.mm0"
rejected deep-part "at dbl_c5: unify failure" mm0-c "$s/dbl9000.mmb" <"$s/deep.part.mm0"

# E's list_take_pad Nil 64 Z, its 64 calls 1 batch in the goal; 1 step in the middle edited
goal pad 6 >"$s/pad6.mm0"
mmb pad6 "$PWD/bootstrap/sx-compiler/eval-test/pad6.scm" "$s/pad6.mm0"
echo "ok: pad6"
step pad-batch pad6 pad6 evd_s sxe_sym middle
echo OK
