#!/usr/bin/env bash
# What the ELF of 1 certified compile does, as closed theorems:
#   ya-prove sx cmd/sxc.scm IN OUT --keep RUN && cmd/sxc-elf.sh RUN DIR [UNIT]
# adds to RUN's claim and proof program defs sxc_in and sxc_out, the values of IN and of OUT's octets as its
# sx_cmd_result has them, and theorem sxc_elf, sxc_mainElf (bootstrap/sx-compiler/top/elf) at them without its
# premises, which the run proves; of a run of cmd/sxv.scm: sxv_text, sxv_out and sxv_elf, sxv_correct
# (bootstrap/sx-compiler/top/verified) at them. UNIT, a path of this tree without extension, is about 1 program, that
# of IN, as bootstrap/sx-compiler/top/cat-says: each theorem T of UNIT.mm0 that begins with (Text Elf: class) and has
# the premises t, r and p of `scs_run` (bootstrap/sx-compiler/top/says) becomes theorem sxv_T at sxv_text and sxv_out
# without them. DIR/proof.mmb is the proof, which mm0-c judges against DIR/joined.mm0,
# the .mm0 files of this tree joined and cut to what the theorems refer to, which trusts the primitives of
# elab/hello/primitives.allow and no other. The run's theorems come from the result
# cache: RUN is not imported as a unit, as a unit's theorems are proved again. YA_ELAB and MM0_C are the programs to
# run, else the flake's
set -euo pipefail
(($# == 2 || $# == 3)) || { echo "usage: cmd/sxc-elf.sh RUN DIR [UNIT]" >&2; exit 2; }
run=$(realpath -e -- "$1")
dir=$(realpath -m -- "$2")
unit=${3-}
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
    refines (elf_regTraces (sxd_bytes sxv_out)) (sxm_traces (srd_prog p)))"
fi
names=${c}_elf also= imports=() closed=()
if [[ -n $unit ]]; then
	[[ $c == sxv && $unit =~ ^[A-Za-z0-9_.+/-]+$ && $unit != /* && /$unit/ != */../* && -f $unit.mm0 ]] || { echo "sxc-elf: $unit is no unit about a run of cmd/sxv.scm" >&2; exit 2; }
	imports=("$unit")
	# NAME, the binders but the first, the program and the statement of each such theorem
	premises='\(t: \$ sx_isList abs_byte Text \$\) \(r: \$ sxv_main Text = sx_ok Elf \$\) \(p: \$ ex_program \(sx_arg1 \(rd_text Text\)\) = sx_Some (\w+) \$\)'
	mapfile -t closed < <(grep -v '^--' "$unit.mm0" | tr -s '\n\t ' ' ' | sed 's/; */;\n/g' |
		sed -nE "s/^theorem (\w+) \(Text Elf: class\) (.*) $premises: \\$ (.*) \\$;\$/\1\t\2\t\3\t\4/p" | sed 's/\bText\b/sxv_text/g; s/\bElf\b/sxv_out/g')
	program=$(printf '%s\n' "${closed[@]}" | cut -f 3 | sort -u)
	[[ $program =~ ^[A-Za-z0-9_]+$ ]] || { echo "sxc-elf: $unit.mm0 has no theorem with these premises, or about 2 programs" >&2; exit 1; }
	names+=$(printf '%s\n' "${closed[@]}" | awk -F '\t' '{ printf ",sxv_%s", $1 }')
	also="(sxv_program (ex_program (sx_arg1 (rd_text input))) (sx_Some ($program)))"
	[[ $(grep -c "^(define also '())\$" "$run/proof.scm") == 1 ]] || { echo "sxc-elf: $1/proof.scm has no place for the program of the text" >&2; exit 1; }
fi
mkdir -p -- "$dir"
rm -f -- "$dir/joined.mm0" "$dir/proof.mmb"
{
	grep '^import ' "$run/claim.mm0"
	printf "import \"$tree/%s.mm0\";\n" "$elf" "${imports[@]}"
	grep -v '^import ' "$run/claim.mm0"
	printf 'def %s: class = $ %s $;\ndef %s_out: class = $ %s $;\n' "$i" "$in" "$c" "$out"
	printf 'theorem %s_elf {%s: set}:\n  $ %s $;\n' "$c" "$vars" "$says"
	for t in "${closed[@]}"; do
		IFS=$'\t' read -r name binders _ states <<<"$t"
		printf 'theorem sxv_%s %s:\n  $ %s $;\n' "$name" "$binders" "$states"
	done
} >"$dir/claim.mm0"
{
	printf '(import (prefix (only (%s) F) elf:))\n' "${elf//\// }"
	for u in "${imports[@]}"; do printf '(import (prefix (only (%s) F) says:))\n' "${u//\// }"; done
	head -n -1 "$run/proof.scm" |
		sed "/^(import-unit P top:F)\$/a (import-unit P elf:F)${unit:+\\n(import-unit P says:F)}" |
		sed "s/^(define also '())\$/(define also '($also))/"
	printf '(def P pub %s () class "%s")\n(def P pub %s_out () class "%s")\n' "$i" "$in" "$c" "$out"
	printf '(theorem P pub %s_elf ((bound %s set))\n\t#"%s"\n\t%s)\n' "$c" "$vars" "$says" \
		"'(ax_mp sx_cmd_result (ax_mp sx_cmd_t0 (!! $proof)))"
	for t in "${closed[@]}"; do
		IFS=$'\t' read -r name binders _ states <<<"$t"
		bound=$({ grep -oE '\{[^}]*\}' <<<"$binders" || true; } | tr -d '{}' | cut -d : -f 1 | tr '\n' ' ')
		binders=$(sed -E 's/\{([^:}]*): (\w+)\}/(bound \1 \2)/g; s/\(([^:)]*): (\w+)\)/(\1 \2)/g' <<<"$binders")
		printf "(theorem P pub sxv_%s (%s)\n\t#\"%s\"\n\t'(!! %s %ssx_cmd_t0 sx_cmd_result sxv_program))\n" "$name" "$binders" "$states" "$name" "$bound"
	done
	printf '%s\n' "$main"
} >"$dir/proof.scm"
cache=${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}
"$lisp" -I elab -I . -I "$dir" "$dir/proof.scm" check --base "$dir" --errors line --cache "$cache" --prune "$names" --out "$dir/proof.mmb" \
	${YA_PROVE_PROGRESS:+--progress "$YA_PROVE_PROGRESS"} >"$dir/prove.log" 2>&1 || { tail -20 "$dir/prove.log" >&2; exit 1; }
"$lisp" elab/mm0-join.scm "$dir/claim.mm0" "$dir/full.mm0"
"$lisp" elab/mm0-prune.scm "$dir/full.mm0" "$dir/proof.mmb.keep" "$dir/joined.mm0" >"$dir/prune.log"
"$lisp" elab/hello-audit.scm "$dir/joined.mm0" >"$dir/prims" || { tail -5 "$dir/prims" >&2; exit 1; }
diff elab/hello/primitives.allow "$dir/prims" >&2 || { echo "sxc-elf: $2/joined.mm0 trusts other primitives" >&2; exit 1; }
for name in ${names//,/ }; do
	grep -q "^theorem $name[ :]" "$dir/joined.mm0" || { echo "sxc-elf: no theorem $name in $2/joined.mm0" >&2; exit 1; }
done
"$mm0c" "$dir/proof.mmb" <"$dir/joined.mm0"
echo "sxc-elf: mm0-c accepts ${names//,/ }, $(stat -c %s "$dir/proof.mmb") bytes"
