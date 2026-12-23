#!/usr/bin/env bash
# What `yc_runs` (runs.mm0) asks of the text TEXT of the YAIR compiler, as a closed theorem, by 1 evaluation of the reader:
#   yc_text_is: sx_isList abs_byte yc_text /\ ex_program (sx_arg1 (rd_text yc_text)) = sx_Some yc_prog
# with def yc_text, the octets of TEXT. mm0-c judges DIR/proof.mmb against DIR/joined.mm0, whose yc_text is compared with TEXT
# Usage: text.sh TEXT DIR, with YA_ELAB and MM0_C the programs to run, else the flake's
set -euo pipefail
(($# == 2)) || { echo "usage: bootstrap/yair-compiler/text.sh TEXT DIR" >&2; exit 2; }
text=$(realpath -e -- "$1") dir=$(realpath -m -- "$2")
cd "$(dirname "$0")/../.."
tree=$(realpath -e .)
YA_ELAB=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
MM0_C=${MM0_C:-$(nix build --no-link --print-out-paths .#mm0-c)/bin/mm0-c}
export YA_ELAB MM0_C PATH="$(dirname "$YA_ELAB"):$(dirname "$MM0_C"):$PATH"
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
mkdir -p -- "$dir"
rm -f -- "$dir/joined.mm0" "$dir/proof.mmb"
me=text
# shellcheck source=../../cmd/driver/steps.sh
source cmd/driver/steps.sh
hold_cache "$cache"
od -An -v -tu1 -w1 "$text" | awk '{ printf "(Cons %d ", $1 } END { printf "Nil"; while (NR--) printf ")"; print "" }' >"$dir/in"
bash cmd/driver/sx.sh bootstrap/yair-compiler/reads.scm "$dir/in" "$dir/datums" --keep "$dir/run"

in=$(sed -n 's/^theorem sx_cmd_result: \$ rd_text \(.*\) = sx_Some .* \$;$/\1/p' "$dir/run/claim.mm0")
[[ -n $in ]] || { echo "text: $1 is not a text of datums" >&2; exit 1; }
[[ $(grep -c "^(define also '())\$" "$dir/run/proof.scm") == 1 ]] || { echo "text: run/proof.scm has no place for the program of the text" >&2; exit 1; }
says='sx_isList abs_byte yc_text /\ ex_program (sx_arg1 (rd_text yc_text)) = sx_Some yc_prog'
{
	grep '^import ' "$dir/run/claim.mm0"
	printf 'import "%s/bootstrap/yair-compiler/link/base.mm0";\n' "$tree"
	grep -v '^import ' "$dir/run/claim.mm0"
	printf 'def yc_text: class = $ %s $;\ntheorem yc_text_is: $ %s $;\n' "$in" "$says"
} >"$dir/claim.mm0"
{
	echo '(import (prefix (only (bootstrap yair-compiler link base) F) base:))'
	head -n -1 "$dir/run/proof.scm" | sed "/^(import-unit P top:F)\$/a (import-unit P base:F)
s/^(define also '())\$/(define also '((yc_program (ex_program (sx_arg1 (rd_text input))) (sx_Some (yc_prog)))))/"
	printf '(def P pub yc_text () class "%s")\n' "$in"
	printf "(theorem P pub yc_text_is () #\"%s\" '(iani sx_cmd_t0 yc_program))\n(define main (proof-main P))\n" "$says"
} >"$dir/proof.scm"
"$YA_ELAB" -I elab -I . -I "$dir" "$dir/proof.scm" check --base "$dir" --errors line --cache "$cache" --prune yc_text_is --out "$dir/proof.mmb" \
	>"$dir/prove.log" 2>&1 || { tail -20 "$dir/prove.log" >&2; exit 1; }
"$YA_ELAB" elab/mm0-join.scm "$dir/claim.mm0" "$dir/full.mm0"
"$YA_ELAB" elab/mm0-prune.scm "$dir/full.mm0" "$dir/proof.mmb.keep" "$dir/joined.mm0" >"$dir/prune.log"
"$YA_ELAB" elab/hello-audit.scm "$dir/joined.mm0" >"$dir/prims" || { tail -5 "$dir/prims" >&2; exit 1; }
# it may need fewer than these, as it is cut to 1 theorem
! grep -vxFf elab/hello/primitives.allow "$dir/prims" >&2 || { echo "text: joined.mm0 trusts other primitives" >&2; exit 1; }
grep -q '^theorem yc_text_is:' "$dir/joined.mm0" || { echo "text: no theorem yc_text_is in joined.mm0" >&2; exit 1; }
"$MM0_C" "$dir/proof.mmb" <"$dir/joined.mm0"
"$YA_ELAB" -I elab -I . cmd/sxoctets.scm "$dir/joined.mm0" yc_text "$text"
echo "text: mm0-c accepts yc_text_is, $(stat -c %s "$dir/proof.mmb") bytes, for $(stat -c %s "$text") octets of text"
