#!/usr/bin/env bash
# The gate of `ya-prove sx-prem`: the main theorem's premises proved and accepted by mm0-c for valid modules of
# ya-elab/tests/sx/data/mods and .../prem, invalid ones refused by the generator, and the negative controls rejected
# by the proof check: the claim's module is not the proved one (claim), a certificate row states a wrong peak (row).
# YA_PROVE is the ya-prove to run, else the flake's; the times and sizes of each run go to its log in the scratch
# directory
set -euo pipefail
cd "$(dirname "$0")/../../../.."
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
mods=ya-elab/tests/sx/data/mods
prem=ya-elab/tests/sx/data/prem
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() { echo "FAIL: $*" >&2; exit 1; }

# case NAME MODULE B K ARG...: the premises of MODULE are proved
case_() {
	local name=$1
	shift
	"$prove" sx-prem "$@" --keep "$s/$name" >"$s/$name.log" 2>&1 || { cat "$s/$name.log" >&2; fail "$name"; }
	grep -q '^theorem sxp_premises: ' "$s/$name/joined.mm0" || fail "$name: no sxp_premises"
	echo "ok: $name"
}
case_ ex "$mods/ex.sxv" 9 5 1
case_ empty "$mods/empty.sxv" 1 1
case_ unfit "$mods/unfit.sxv" 9 5
case_ ops "$prem/ops.sxv" 9 5 7
case_ flow "$prem/flow.sxv" 9 5 3
case_ fg2 "$prem/fg2.sxv" 9 5 1

# rejected NAME REASON ARG...: sx-prem on ARG... fails, its output has REASON
rejected() {
	local name=$1 reason=$2
	shift 2
	if "$prove" sx-prem "$@" >"$s/$name.log" 2>&1; then fail "control $name accepted"; fi
	grep -qF -- "$reason" "$s/$name.log" || { cat "$s/$name.log" >&2; fail "control $name rejected for another reason"; }
	echo "ok: $name rejected"
}
rejected two "more than 1 parameter" "$mods/two.sxv" 9 5 1 2
rejected huge "more than 65536 pages" "$mods/huge.sxv" 9 5
rejected none "no function" "$mods/none.sxv" 9 5
rejected ops-mods "Z64 without its operands" "$mods/ops.sxv" 9 5 7
rejected flow-mods "BrIf without its operands" "$mods/flow.sxv" 9 5 3
rejected args "0 arguments for 1 parameters" "$mods/ex.sxv" 9 5
rejected table "a table exponent past 31" "$mods/ex.sxv" 9 32 1
rejected claim "no proof of the premises" "$mods/ex.sxv" 9 5 1 --control claim
rejected row "no proof of the premises" "$mods/ex.sxv" 9 5 1 --control row
