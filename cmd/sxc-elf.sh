#!/usr/bin/env bash
# What the ELF of 1 certified compile does, as 1 closed theorem:
#   ya-prove sx cmd/sxc.scm IN OUT --unit UNIT && cmd/sxc-elf.sh UNIT DIR
# writes the unit UNIT-elf: defs sxc_in and sxc_out, the values of IN and of OUT's octets as UNIT's sx_cmd_result
# has them, and theorem sxc_elf, sxc_mainElf (bootstrap/sx-compiler/top/elf) at them without its premises, which
# UNIT proves; then its proof DIR/proof.mmb, which mm0-c judges against DIR/joined.mm0, the .mm0 files of this tree
# joined and cut to what sxc_elf refers to. Of a UNIT made with cmd/sxv.scm: sxv_text, sxv_out and sxv_elf, sxv_correct
# (bootstrap/sx-compiler/top/verified) at them, whose hypothesis on the pass to YAIR with objects stays. UNIT is a path
# without extension under a root of this tree. YA_ELAB and MM0_C are the programs to run, else the flake's
set -euo pipefail
(($# == 2)) || { echo "usage: cmd/sxc-elf.sh UNIT DIR" >&2; exit 2; }
unit=$(realpath -m -- "$1")
dir=$(realpath -m -- "$2")
cd "$(dirname "$0")/.."
tree=$(realpath -e .)
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
mm0c=${MM0_C:-$(nix build --no-link --print-out-paths .#mm0-c)/bin/mm0-c}
rel=${unit#"$tree"/}
[[ $rel != "$unit" && $rel =~ ^[A-Za-z0-9_.+/-]+$ && -f $unit.mm0 && -f $unit.scm ]] || { echo "sxc-elf: $1 is not a unit of $tree" >&2; exit 2; }
c=$(sed -n 's/^theorem sx_cmd_result: \$ \(sx[cv]\)_main .*/\1/p' "$unit.mm0")
result="^theorem sx_cmd_result: \\\$ ${c}_main \\(.*\\) = sx_ok (\\(.*\\)) \\\$;\$"
in=$(sed -n "s/$result/\1/p" "$unit.mm0")
out=$(sed -n "s/$result/\2/p" "$unit.mm0")
[[ -n $in && -n $out ]] || { echo "sxc-elf: $1 is not about a compile of sxc_main or sxv_main" >&2; exit 1; }
if [[ $c == sxc ]]; then
	i=sxc_in elf=bootstrap/sx-compiler/top/elf vars='k p b' hyp='' proof='sxc_mainElf k p b'
	read='sxc_read sxc_in sx_Nil sx_Nil sx_Nil sx_Nil sx_Nil'
	says="E. k E. p E. b ((
    ((sx_isNat k /\\ sx_isCProg p) /\\ sx_isList sxt_BBlock b) /\\
    (($read = sx_read k p /\\ ck_prog p = sx_True) /\\
      (lo_prog (fb_prog p) k = sx_Some b /\\ ab_image b = sx_Some sxc_out))) /\\
    refines (elf_traces (sxd_bytes sxc_out)) (yb_traces (sxd_prog b)))"
else
	i=sxv_text elf=bootstrap/sx-compiler/top/verified vars='d p x q' proof='sxv_correct d p x q sim'
	hyp='sx_isList sxt_SFun x /\ sk_compile x = sx_Some q -> refines (yo_traces (yod_prog q)) (sxm_traces (srd_prog x))'
	says="E. p (
    (E. d (sxt_text (sxd_bytes sxv_text) d /\\ ex_program d = sx_Some p) /\\
      A. d (sxt_text (sxd_bytes sxv_text) d -> ex_program d = sx_Some p)) /\\
    refines (elf_traces (sxd_bytes sxv_out)) (sxm_traces (srd_prog p)))"
fi
{
	printf 'import "%s.mm0";\nimport "%s.mm0";\n' "$(basename "$unit")" "$(realpath -m --relative-to="$(dirname "$unit")" "$tree/$elf")"
	printf 'def %s: class = $ %s $;\ndef %s_out: class = $ %s $;\n' "$i" "$in" "$c" "$out"
	printf 'theorem %s_elf {%s: set}%s:\n  $ %s $;\n' "$c" "$vars" "${hyp:+ (sim: \$ $hyp \$)}" "$says"
} >"$unit-elf.mm0"
cat >"$unit-elf.scm" <<END
(define-library (${rel//\// }-elf)
	(import (owl toplevel) (core file)
		(prefix (only (${rel//\// }) F) run:)
		(prefix (only (${elf//\// }) F) elf:))
	(export F)
	(begin
		(define F (unit "$rel-elf"))
		(import-unit F run:F)
		(import-unit F elf:F)
		(def F pub $i () class "$in")
		(def F pub ${c}_out () class "$out")
		(theorem F pub ${c}_elf ((bound $vars set)${hyp:+ (sim #\"$hyp\")})
			#"$says"
			'(ax_mp sx_cmd_result (ax_mp sx_cmd_t0 (!! $proof))))))
END
mkdir -p -- "$dir"
printf '(import (core file) (core main) (prefix (only (%s-elf) F) top:))\n(define P (proof-file "%s-elf.mm0"))\n(import-unit P top:F)\n(define main (proof-main P))\n' \
	"${rel//\// }" "$rel" >"$dir/top.scm"
cache=${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}
"$lisp" -I elab -I . "$dir/top.scm" check --base "$tree" --errors line --cache "$cache" --prune "${c}_elf" --out "$dir/proof.mmb" \
	${YA_PROVE_PROGRESS:+--progress "$YA_PROVE_PROGRESS"} >"$dir/prove.log" 2>&1 || { tail -20 "$dir/prove.log" >&2; exit 1; }
"$lisp" elab/mm0-join.scm "$unit-elf.mm0" "$dir/full.mm0"
"$lisp" elab/mm0-prune.scm "$dir/full.mm0" "$dir/proof.mmb.keep" "$dir/joined.mm0" >"$dir/prune.log"
"$mm0c" "$dir/proof.mmb" <"$dir/joined.mm0"
echo "sxc-elf: mm0-c accepts ${c}_elf, $(stat -c %s "$dir/proof.mmb") bytes"
