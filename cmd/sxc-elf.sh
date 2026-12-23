#!/usr/bin/env bash
# What the ELF of 1 certified compile does, as 1 closed theorem:
#   ya-prove sx cmd/sxc.scm IN OUT --keep RUN && cmd/sxc-elf.sh RUN DIR
# adds to RUN's claim and proof program defs sxc_in and sxc_out, the values of IN and of OUT's octets as its
# sx_cmd_result has them, and theorem sxc_elf, sxc_mainElf (bootstrap/sx-compiler/top/elf) at them without its
# premises, which the run proves; of a run of cmd/sxv.scm: sxv_text, sxv_out and sxv_elf, sxv_correct
# (bootstrap/sx-compiler/top/verified) at them. DIR/proof.mmb is the proof, which mm0-c judges against DIR/joined.mm0,
# the .mm0 files of this tree joined and cut to what the theorem refers to. The run's theorems come from the result
# cache: RUN is not imported as a unit, as a unit's theorems are proved again. YA_ELAB and MM0_C are the programs to
# run, else the flake's
set -euo pipefail
(($# == 2)) || { echo "usage: cmd/sxc-elf.sh RUN DIR" >&2; exit 2; }
run=$(realpath -e -- "$1")
dir=$(realpath -m -- "$2")
cd "$(dirname "$0")/.."
tree=$(realpath -e .)
[[ $dir != "$run" ]] || { echo "sxc-elf: DIR is RUN" >&2; exit 2; }
if grep '^import ' "$run/claim.mm0" | grep -qvF "import \"$tree/"; then
	echo "sxc-elf: the claim of $1 is not about the files of $tree" >&2
	exit 2
fi
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
mm0c=${MM0_C:-$(nix build --no-link --print-out-paths .#mm0-c)/bin/mm0-c}
c=$(sed -n 's/^theorem sx_cmd_result: \$ \(sx[cv]\)_main .*/\1/p' "$run/claim.mm0")
result='^theorem sx_cmd_result: \$ sx[cv]_main \(.*\) = sx_ok \(.*\) \$;$'
in=$(sed -n "s/$result/\1/p" "$run/claim.mm0")
out=$(sed -n "s/$result/\2/p" "$run/claim.mm0")
[[ -n $in && -n $out ]] || { echo "sxc-elf: $1 is not about a compile of sxc_main or sxv_main" >&2; exit 1; }
main='(define main (proof-main P))'
[[ $(tail -n 1 "$run/proof.scm") == "$main" ]] || { echo "sxc-elf: $1/proof.scm is not a generated proof program" >&2; exit 1; }
if [[ $c == sxc ]]; then
	i=sxc_in elf=bootstrap/sx-compiler/top/elf vars='k p b' proof='sxc_mainElf k p b'
	read='sxc_read sxc_in sx_Nil sx_Nil sx_Nil sx_Nil sx_Nil'
	says="E. k E. p E. b ((
    ((sx_isNat k /\\ sx_isCProg p) /\\ sx_isList sxt_BBlock b) /\\
    (($read = sx_read k p /\\ ck_prog p = sx_True) /\\
      (lo_prog (fb_prog p) k = sx_Some b /\\ ab_image b = sx_Some sxc_out))) /\\
    refines (elf_traces (sxd_bytes sxc_out)) (yb_traces (sxd_prog b)))"
else
	i=sxv_text elf=bootstrap/sx-compiler/top/verified vars='d p' proof='sxv_correct d p'
	says="E. p (
    (E. d (sxt_text (sxd_bytes sxv_text) d /\\ ex_program d = sx_Some p) /\\
      A. d (sxt_text (sxd_bytes sxv_text) d -> ex_program d = sx_Some p)) /\\
    refines (elf_traces (sxd_bytes sxv_out)) (sxm_traces (srd_prog p)))"
fi
mkdir -p -- "$dir"
{
	grep '^import ' "$run/claim.mm0"
	printf 'import "%s.mm0";\n' "$tree/$elf"
	grep -v '^import ' "$run/claim.mm0"
	printf 'def %s: class = $ %s $;\ndef %s_out: class = $ %s $;\n' "$i" "$in" "$c" "$out"
	printf 'theorem %s_elf {%s: set}:\n  $ %s $;\n' "$c" "$vars" "$says"
} >"$dir/claim.mm0"
{
	printf '(import (prefix (only (%s) F) elf:))\n' "${elf//\// }"
	head -n -1 "$run/proof.scm" | sed '/^(import-unit P top:F)$/a (import-unit P elf:F)'
	printf '(def P pub %s () class "%s")\n(def P pub %s_out () class "%s")\n' "$i" "$in" "$c" "$out"
	printf '(theorem P pub %s_elf ((bound %s set))\n\t#"%s"\n\t%s)\n%s\n' "$c" "$vars" "$says" \
		"'(ax_mp sx_cmd_result (ax_mp sx_cmd_t0 (!! $proof)))" "$main"
} >"$dir/proof.scm"
cache=${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}
"$lisp" -I elab -I . -I "$dir" "$dir/proof.scm" check --base "$dir" --errors line --cache "$cache" --prune "${c}_elf" --out "$dir/proof.mmb" \
	${YA_PROVE_PROGRESS:+--progress "$YA_PROVE_PROGRESS"} >"$dir/prove.log" 2>&1 || { tail -20 "$dir/prove.log" >&2; exit 1; }
"$lisp" elab/mm0-join.scm "$dir/claim.mm0" "$dir/full.mm0"
"$lisp" elab/mm0-prune.scm "$dir/full.mm0" "$dir/proof.mmb.keep" "$dir/joined.mm0" >"$dir/prune.log"
"$mm0c" "$dir/proof.mmb" <"$dir/joined.mm0"
echo "sxc-elf: mm0-c accepts ${c}_elf, $(stat -c %s "$dir/proof.mmb") bytes"
