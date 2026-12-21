#!/usr/bin/env bash
# The gate of `ya-prove sx-prem`: the main theorem's premises proved and accepted by mm0-c for valid modules of
# ya-elab/tests/sx/data/mods and .../prem, invalid ones and module files of other than 1 datum refused by the
# generator, and the negative controls rejected: by the proof check, the claim's module is not the proved one (claim,
# then by mm0-c with the honest MMB), a certificate row states a wrong peak (row); by mm0-c, ex's MMB against premises
# for another budget (spec) or another module (piece); by the read-back (prem-check.scm), another module, budget,
# table exponent or argument than asked for, or a .mm0 that is not the shipped files' (r-*). The decoders on the
# inputs (--decoders, dec-*) likewise: a wrong module claimed (dec-claim), another budget at mm0-c (dec-spec), other
# inputs or the premises' .mm0 at the read-back (rd-*). YA_PROVE is the ya-prove
# to run, else the flake's, YA_ELAB the ya-elab; the times and sizes of each run go to its log in the scratch directory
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
# ex again as a unit for others to import, written under work/ and removed after
unit=work/SX/cmd/prem/gate-unit-$$
trap 'rm -f -- "$unit.scm" "$unit.mm0"; rm -rf -- "$s"' EXIT
"$prove" sx-prem "$mods/ex.sxv" 9 5 1 --unit "$unit" >"$s/unit.log" 2>&1 || { cat "$s/unit.log" >&2; fail unit; }
[[ $(head -1 "$unit.mm0") == 'import "lemmas.mm0";' ]] || fail "unit: its import is not relative"
grep -q '^theorem sxp_premises: ' "$unit.mm0" || fail "unit: no sxp_premises"
grep -qF "(define F (unit \"SX/cmd/prem/gate-unit-$$\"))" "$unit.scm" || fail "unit: not the unit"
! grep -q '^(\(def\|theorem\|import-unit\|generate\) P ' "$unit.scm" || fail "unit: a form on P"
echo "ok: unit"
case_ empty "$mods/empty.sxv" 1 1
case_ unfit "$mods/unfit.sxv" 9 5
case_ ops "$prem/ops.sxv" 9 5 7
case_ flow "$prem/flow.sxv" 9 5 3
case_ fg2 "$prem/fg2.sxv" 9 5 1
# dec NAME MODULE B K ARG...: the decoders on the inputs are proved
dec() {
	local name=$1
	shift
	"$prove" sx-prem "$@" --decoders --keep "$s/$name" >"$s/$name.log" 2>&1 || { cat "$s/$name.log" >&2; fail "$name"; }
	grep -q '^theorem sxp_decMod: ' "$s/$name/joined.mm0" || fail "$name: no sxp_decMod"
	grep -q '^theorem sxp_tyMod: ' "$s/$name/joined.mm0" || fail "$name: no sxp_tyMod"
	! grep -q '^theorem sxp_premises: ' "$s/$name/joined.mm0" || fail "$name: the premises too"
	echo "ok: $name"
}
dec dec-ex "$mods/ex.sxv" 9 5 1
dec dec-empty "$mods/empty.sxv" 1 1
dec dec-flow "$prem/flow.sxv" 9 5 3
dec dec-ops "$prem/ops.sxv" 9 5 7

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
printf '%s\n' "$(<"$mods/ex.sxv")" SNil >"$s/trailing.sxv"
rejected trailing "2 data, not 1" "$s/trailing.sxv" 9 5 1
printf '(Module\n' >"$s/open.sxv"
rejected open "not read as data" "$s/open.sxv" 9 5 1
rejected claim "no proof of the premises" "$mods/ex.sxv" 9 5 1 --control claim
grep -qF 'sx-prem: control: mm0-c rejects the claim with the honest proofs' "$s/claim.log" || { cat "$s/claim.log" >&2; fail "claim: not judged by mm0-c"; }
grep -q '^at sxp_mod: ' "$s/claim.log" || { cat "$s/claim.log" >&2; fail "claim: mm0-c rejects another declaration"; }
echo "ok: claim rejected by mm0-c"
rejected row "no proof of the premises" "$mods/ex.sxv" 9 5 1 --control row
rejected dec-claim "no proof of the premises" "$mods/ex.sxv" 9 5 1 --decoders --control claim
grep -qF 'sx-prem: control: mm0-c rejects the claim with the honest proofs' "$s/dec-claim.log" || { cat "$s/dec-claim.log" >&2; fail "dec-claim: not judged by mm0-c"; }
grep -q '^at sxp_decMod: ' "$s/dec-claim.log" || { cat "$s/dec-claim.log" >&2; fail "dec-claim: mm0-c rejects another declaration"; }
echo "ok: dec-claim rejected by mm0-c"
rejected dec-row "usage: " "$mods/ex.sxv" 9 5 1 --decoders --control row

# judged NAME REASON COMMAND...: COMMAND fails with REASON
judged() {
	local name=$1 reason=$2
	shift 2
	if "$@" >"$s/$name.log" 2>&1; then fail "control $name accepted"; fi
	grep -qF -- "$reason" "$s/$name.log" || { cat "$s/$name.log" >&2; fail "control $name rejected for another reason"; }
	echo "ok: $name rejected"
}
# ex's MMB against its joined .mm0 with the premises for another budget (spec), or another peak in sxp_mod (piece)
mm0c=$(nix build --no-link --print-out-paths .#mm0-c)/bin/mm0-c
sed 's/^\(theorem sxp_premises: \$ (ws_valid sxp_mod \/\\ fg_room sxp_mod\) (Tb1 (Tb0 (Tb0 (Tb1 mz))))/\1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))/' "$s/ex/joined.mm0" >"$s/spec.mm0"
! cmp -s "$s/ex/joined.mm0" "$s/spec.mm0" || fail "spec control unchanged"
judged spec 'at sxp_premises: ' "$mm0c" "$s/ex/proof.mmb" <"$s/spec.mm0"
sed '/^def sxp_mod: /s/ (Tb0 (Tb1 mz))) bytes_empty) / (Tb1 (Tb1 mz))) bytes_empty) /' "$s/ex/joined.mm0" >"$s/piece.mm0"
! cmp -s "$s/ex/joined.mm0" "$s/piece.mm0" || fail "piece control unchanged"
judged piece 'at sxp_mod: ' "$mm0c" "$s/ex/proof.mmb" <"$s/piece.mm0"
# the read-back on its own, on ex's judged pair: another module, budget, table exponent or argument
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
# trusted.mm0 imports the shipped files, the roots (roots.sh) next to the ya-elab sources ya-prove runs (prem.sh)
root=$(realpath -e -- "$(sed -n 's/^runtime=//p' "$prove")/..")
check() { "$lisp" -I ya-elab ya-elab/sx-cmd/prem-check.scm "$s/ex/joined.mm0" "$s/ex/trusted.mm0" "$root" "$@"; }
check "$mods/ex.sxv" 9 5 1 >"$s/r-ok.log" || { cat "$s/r-ok.log" >&2; fail r-ok; }
echo "ok: r-ok"
judged r-module 'sxp_mod is not the module of' check "$prem/ops.sxv" 9 5 1
judged r-budget 'is for the budget 9, not 8' check "$mods/ex.sxv" 8 5 1
judged r-table 'is for the table exponent 5, not 4' check "$mods/ex.sxv" 9 4 1
judged r-args 'is for the arguments (1), not (2)' check "$mods/ex.sxv" 9 5 2
judged r-spec 'not declarations of' "$lisp" -I ya-elab ya-elab/sx-cmd/prem-check.scm "$s/piece.mm0" "$s/ex/trusted.mm0" "$root" "$mods/ex.sxv" 9 5 1
# dec-ex's MMB against the decoder on another budget (dec-spec); the read-back of dec-ex on other inputs
sed '/^theorem sxp_decB: /s/ = (Tb1 (Tb0 (Tb0 (Tb1 mz)))) \$;$/ = (Tb0 (Tb0 (Tb0 (Tb1 mz)))) $;/' "$s/dec-ex/joined.mm0" >"$s/dec-spec.mm0"
! cmp -s "$s/dec-ex/joined.mm0" "$s/dec-spec.mm0" || fail "dec-spec control unchanged"
judged dec-spec 'at sxp_decB: ' "$mm0c" "$s/dec-ex/proof.mmb" <"$s/dec-spec.mm0"
# dec-ex's MMB against K typed as sx_B0 sx_Z, no natural (ty-spec)
sed '/^theorem sxp_tyK: /s/ (sx_B1 (sx_B0 (sx_B1 (sx_Z))))) \$;$/ (sx_B0 (sx_Z))) $;/' "$s/dec-ex/joined.mm0" >"$s/ty-spec.mm0"
! cmp -s "$s/dec-ex/joined.mm0" "$s/ty-spec.mm0" || fail "ty-spec control unchanged"
judged ty-spec 'at sxp_tyK: ' "$mm0c" "$s/dec-ex/proof.mmb" <"$s/ty-spec.mm0"
dcheck() { "$lisp" -I ya-elab ya-elab/sx-cmd/prem-check.scm --decoders "$s/dec-ex/joined.mm0" "$s/dec-ex/trusted.mm0" "$root" "$@"; }
dcheck "$mods/ex.sxv" 9 5 1 >"$s/rd-ok.log" || { cat "$s/rd-ok.log" >&2; fail rd-ok; }
echo "ok: rd-ok"
judged rd-module 'sxp_decMod is not the decoder on the module of' dcheck "$prem/ops.sxv" 9 5 1
judged rd-budget 'sxp_decB does not state the inputs' dcheck "$mods/ex.sxv" 8 5 1
judged rd-args 'sxp_decArgs does not state the inputs' dcheck "$mods/ex.sxv" 9 5 2
# the read-back of a claim whose sxp_tyK types another K, the decoders the same (rd-type)
for f in joined trusted; do sed '/^theorem sxp_tyK: /s/ (sx_B1 (sx_B0 (sx_B1 (sx_Z))))) \$;$/ (sx_B0 (sx_B1 (sx_Z)))) $;/' "$s/dec-ex/$f.mm0" >"$s/rd-type-$f.mm0"; done
! cmp -s "$s/dec-ex/trusted.mm0" "$s/rd-type-trusted.mm0" || fail "rd-type control unchanged"
judged rd-type 'sxp_tyK does not state the inputs' "$lisp" -I ya-elab ya-elab/sx-cmd/prem-check.scm --decoders "$s/rd-type-joined.mm0" "$s/rd-type-trusted.mm0" "$root" "$mods/ex.sxv" 9 5 1
judged rd-premises "its own declarations are not a claim's" "$lisp" -I ya-elab ya-elab/sx-cmd/prem-check.scm --decoders "$s/ex/joined.mm0" "$s/ex/trusted.mm0" "$root" "$mods/ex.sxv" 9 5 1
echo OK
