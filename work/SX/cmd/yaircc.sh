#!/usr/bin/env bash
# The YAIR entry of the certified compiler, through the backend only: IN.yair (work/SX/cmd/yair.scm's surface) to the
# amd64 ELF OUT. yair.scm translates IN (untrusted) to the backend's blocks L and data D; `ya-prove sx
# work/SX/cmd/bk.scm` proves `sx_cmd_result: p4c_compile_cv L D = sx_ok O`, which mm0-c checks, and writes OUT
# from that theorem. work/SX/cmd/bke2e's `sxc_bk_e2e` turns it into R3's `p4c_refines` for OUT under its premises
# (Li, Di, O there: the theorem's blocks, data and octets). Then work/SX/cmd/bkprem.scm states hL, hD, hJ, hT and hH
# at the same blocks and data as `sxy_premises`, proved by the evaluator and checked by mm0-c, when block 0 takes no
# entry values and there are no tables; else, or with --no-prem, they are printed as left with hS.
# Usage: yaircc.sh IN.yair OUT.elf [--keep DIR] [--no-prem]
# DIR (default OUT.proof) gets term.in (the translated L and D, to audit), bk/ (claim.mm0, joined.mm0, proof.mmb,
# logs) and prem/ (the same for sxy_premises). Nothing is written unless all succeeds. Exit 1 IN refused, 2 usage,
# 3 the prover or mm0-c refused. YA_ELAB, YA_PROVE, MM0_C: the ya-elab, ya-prove and mm0-c to run, else the flake's
set -euo pipefail
me=yaircc
usage() { echo "usage: $me.sh IN.yair OUT.elf [--keep DIR] [--no-prem]" >&2; exit 2; }
err() { echo "$me: error: $1" >&2; exit "$2"; }
(($# >= 2)) || usage
in=$(realpath -e -- "$1") || err "cannot read $1" 1
out=$(realpath -m -- "$2")
shift 2
keep=$out.proof prem=1
while (($#)); do
	case $1 in
	--keep) (($# >= 2)) || usage; keep=$(realpath -m -- "$2"); shift ;;
	--no-prem) prem= ;;
	*) usage ;;
	esac
	shift
done
[[ ! -e $out ]] || err "$out exists" 2
[[ ! -e $keep ]] || err "$keep exists" 2
root=$(realpath "$(dirname "${BASH_SOURCE[0]}")/../../..")
cd "$root"
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
[[ -z $prem ]] || mm0c=${MM0_C:-$(nix build --no-link --print-out-paths .#mm0-c)/bin/mm0-c}
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
s=$(mktemp -d "$keep.XXXXXX")
trap 'rm -rf -- "$s"' EXIT

"$lisp" -I work work/SX/cmd/yair.scm "$in" "$s/term.in" || exit 1
if ! "$prove" sx work/SX/cmd/bk.scm "$s/term.in" "$s/out.elf" --keep "$s/bk" >"$s/bk.log" 2>&1; then
	tail -n 30 "$s/bk.log" >&2
	err "ya-prove sx refused the backend run" 3
fi
theorem=$(grep '^theorem sx_cmd_result: ' "$s/bk/joined.mm0") || err "no sx_cmd_result in the judged .mm0" 3
[[ $theorem == "theorem sx_cmd_result: \$ p4c_compile_cv "* ]] || err "the theorem is not about p4c_compile_cv" 3
# the premises of sxc_bk_e2e but its hc, which the theorem above is
premises=$(awk '/^theorem sxc_bk_e2e /{on=1} on{printf "%s ", $0} on&&/[$];$/{exit}' work/SX/cmd/bke2e.mm0 | tr -s ' ' |
	grep -o '(h[A-Za-z]*: [$][^$]*[$])' | grep -v '^(hc:' | sed 's/^(\(h[A-Za-z]*\): [$] \(.*\) [$])$/  - \1: \2/') ||
	err "no premises of sxc_bk_e2e in work/SX/cmd/bke2e.mm0" 3
# hL hD hJ hT hH at the theorem's blocks and data: proved, else why not
proved= why="--no-prem"
if [[ -n $prem ]]; then
	mkdir -- "$s/prem"
	status=0
	"$lisp" -I work work/SX/cmd/bkprem.scm "$s/term.in" "$s/prem" "$root/work" 2>"$s/prem/why" || status=$?
	((status <= 1)) || { cat "$s/prem/why" >&2; err "bkprem.scm failed" 3; }
	if ((status == 1)); then
		why=$(sed 's/^bkprem: //' "$s/prem/why")
	else
		RUST_MIN_STACK=67108864 "$lisp" -I ya-elab -I work -I "$s/prem" "$s/prem/proof.scm" check --base "$s/prem" --errors line \
			--out "$s/prem/proof.mmb" ${cache:+--cache "$cache"} >"$s/prem/prove.log" 2>&1 ||
			{ tail -n 30 "$s/prem/prove.log" >&2; err "the evaluator did not prove the premises" 3; }
		"$lisp" ya-elab/mm0-join.scm "$s/prem/claim.mm0" "$s/prem/joined.mm0" || err "cannot join the premises' claim" 3
		"$mm0c" "$s/prem/proof.mmb" <"$s/prem/joined.mm0" >"$s/prem/judge.log" 2>&1 ||
			{ cat "$s/prem/judge.log" >&2; err "mm0-c rejects the premises' proof" 3; }
		lt=$(sed -n 's/^theorem sxy_tyL: [$] sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) \(.*\) [$];$/\1/p' "$s/prem/joined.mm0")
		dt=$(sed -n 's/^theorem sxy_tyD: [$] sx_isc_Data sxt_c_CodeVal \(.*\) [$];$/\1/p' "$s/prem/joined.mm0")
		[[ -n $lt && -n $dt && $theorem == "theorem sx_cmd_result: \$ p4c_compile_cv $lt $dt = "* ]] ||
			err "sxy_premises is not at the theorem's blocks and data" 3
		grep -q '^theorem sxy_premises {j s t: set}: ' "$s/prem/joined.mm0" || err "no sxy_premises in the judged .mm0" 3
		proved=1
		premises=$(grep '^  - hS: ' <<<"$premises")
	fi
fi
mv -- "$s/bk.log" "$s/bk/ya-prove.log"
chmod +x "$s/out.elf"
mv -T -- "$s/out.elf" "$out"
mv -T -- "$s" "$keep"
trap - EXIT
echo "$me: term: $keep/term.in"
echo "$me: theorem: $theorem"
if [[ -n $proved ]]; then
	echo "$me: premises proved: hL hD hJ hT hH as sxy_premises in $keep/prem/joined.mm0"
	echo "$me:   checked by: mm0-c $keep/prem/proof.mmb < $keep/prem/joined.mm0"
else
	echo "$me: premises not proved here: $why"
fi
echo "$me: premises left:"
echo "$premises"
echo "$me: wrote $out ($(wc -c <"$out") octets)"
