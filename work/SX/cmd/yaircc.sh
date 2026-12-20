#!/usr/bin/env bash
# The YAIR entry of the certified compiler, through the backend only: IN.yair (work/SX/cmd/yair.scm's surface) to the
# amd64 ELF OUT. yair.scm translates IN (untrusted) to the backend's blocks L and data D; `ya-prove sx
# work/SX/cmd/bk.scm` proves `sx_cmd_result: p4c_compile_cv L D = sx_ok O`, which mm0-c checks, and writes OUT
# from that theorem. work/SX/cmd/bke2e's `sxc_bk_e2e` turns it into R3's `p4c_refines` for OUT under its premises
# (Li, Di, O there: the theorem's blocks, data and octets). Then work/SX/cmd/bkprem.scm states hL, hD, hJ, hT and hH
# at the same blocks and data as `sxy_premises: sxc_bkPrem L D` (bke2e's `sxc_bk_e2eP` takes it), proved by the
# evaluator, checked by mm0-c against the shipped .mm0 files beside ya-prove's runtime, and read back by
# bkprem-check.scm (ZF's axioms, the pinned defs, the claim's own only the defs sxy_L, sxy_D and closed theorems)
# when bkprem.scm has a proof (none when a premise is false); else, or with --no-prem, they are printed
# as left with hS. The premises are proved beside the backend run (they need only L and D), the read-back after it.
# A failed premises proof fails the run.
# Usage: yaircc.sh IN.yair OUT.elf [--keep DIR] [--no-prem]
# DIR (default OUT.proof) gets term.in (the translated L and D, to audit), bk/ (claim.mm0, joined.mm0, proof.mmb,
# logs) and prem/ (the same for sxy_premises). Nothing is written unless all succeeds. Exit 1 IN refused, 2 usage,
# 3 the prover or mm0-c refused, or an internal check failed. YA_ELAB, YA_PROVE, MM0_C: the ya-elab, ya-prove and
# mm0-c to run, else the flake's; YA_RUNTIME the ya-elab runtime with the shipped work/ beside it, else ya-prove's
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
# the ya-elab runtime and the shipped .mm0 files beside it, which ya-prove judges against
runtime=${YA_RUNTIME:-$(sed -n 's/^runtime=//p' "$prove")}
[[ -n $runtime && -f $runtime/sx-cmd/trust.scm && -f $runtime/../work/SX/cmd/bke2e.mm0 && -f $runtime/../work/SX/eval/lemmas.mm0 ]] ||
	err "no ya-elab runtime with the shipped .mm0 files for $prove (YA_RUNTIME)" 3
spec=$(realpath -- "$runtime/../work")
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
s=$(mktemp -d "$keep.XXXXXX")
pid=
# the premises job is a process group of its own (set -m), so an early exit ends it with all it started
trap 'if [[ -n $pid ]]; then kill -- -"$pid" 2>/dev/null; wait "$pid" || true; fi; rm -rf -- "$s"' EXIT

# hL hD hJ hT hH at L and D, in $s/prem: the outcome is the file it ends with, `proved` (judged by mm0-c) or
# `unproved` (why in $s/prem/why), with exit 0; any other exit, or neither file, is a failure (the reason on stderr)
prem-prove() {
	local status=0
	"$lisp" -I work work/SX/cmd/bkprem.scm "$s/term.in" "$s/prem" "$root/work" 2>"$s/prem/why" || status=$?
	((status <= 1)) || { cat "$s/prem/why" >&2; err "bkprem.scm failed ($status)" 3; }
	if ((status == 1)); then
		: >"$s/prem/unproved"
		return 0
	fi
	RUST_MIN_STACK=67108864 "$lisp" -I ya-elab -I work -I "$s/prem" "$s/prem/proof.scm" check --base "$s/prem" --errors line \
		--out "$s/prem/proof.mmb" --cache "$cache" >"$s/prem/prove.log" 2>&1 ||
		{ tail -n 30 "$s/prem/prove.log" >&2; err "the evaluator did not prove the premises" 3; }
	# judged against the shipped files, as ya-prove sx-prem does: the claim's imports moved to them
	local claim
	claim=$(<"$s/prem/claim.mm0")
	printf '%s\n' "${claim//\"$root\/work\//\"$spec/}" >"$s/prem/trusted.mm0"
	"$lisp" "$runtime/mm0-join.scm" "$s/prem/trusted.mm0" "$s/prem/joined.mm0" || err "cannot join the premises' claim" 3
	"$mm0c" "$s/prem/proof.mmb" <"$s/prem/joined.mm0" >"$s/prem/judge.log" 2>&1 ||
		{ cat "$s/prem/judge.log" >&2; err "mm0-c rejects the premises' proof" 3; }
	: >"$s/prem/proved"
}

"$lisp" -I work work/SX/cmd/yair.scm "$in" "$s/term.in" || exit 1
if [[ -n $prem ]]; then
	mkdir -- "$s/prem"
	set -m
	(prem-prove) >"$s/prem/out" 2>"$s/prem/err" &
	pid=$!
	set +m
fi
bk=0
"$prove" sx work/SX/cmd/bk.scm "$s/term.in" "$s/out.elf" --keep "$s/bk" >"$s/bk.log" 2>&1 || bk=$?
pok=1
if [[ -n $pid ]]; then
	pst=0
	wait "$pid" || pst=$?
	pid=
	# exactly 1 outcome file and exit 0, else the premises step failed
	outcomes=0
	[[ ! -e $s/prem/proved ]] || ((++outcomes))
	[[ ! -e $s/prem/unproved ]] || ((++outcomes))
	((pst == 0 && outcomes == 1)) || pok=
fi
# the backend's failure first, then the premises', each with its own log
((bk == 0)) || { tail -n 30 "$s/bk.log" >&2; echo "$me: error: ya-prove sx refused the backend run" >&2; }
[[ -n $pok ]] || { cat "$s/prem/out" "$s/prem/err" >&2; echo "$me: error: the premises step failed (exit $pst)" >&2; }
((bk == 0)) && [[ -n $pok ]] || exit 3
theorem=$(grep '^theorem sx_cmd_result: ' "$s/bk/joined.mm0") || err "no sx_cmd_result in the judged .mm0" 3
[[ $theorem == "theorem sx_cmd_result: \$ p4c_compile_cv "* ]] || err "the theorem is not about p4c_compile_cv" 3
# the premises of sxc_bk_e2e but its hc, which the theorem above is
premises=$(awk '/^theorem sxc_bk_e2e /{on=1} on{printf "%s ", $0} on&&/[$];$/{exit}' "$spec/SX/cmd/bke2e.mm0" | tr -s ' ' |
	grep -o '(h[A-Za-z]*: [$][^$]*[$])' | grep -v '^(hc:' | sed 's/^(\(h[A-Za-z]*\): [$] \(.*\) [$])$/  - \1: \2/') ||
	err "no premises of sxc_bk_e2e in $spec/SX/cmd/bke2e.mm0" 3
# hL hD hJ hT hH at the theorem's blocks and data: proved, else why not
proved= why="--no-prem"
if [[ -n $prem ]]; then
	if [[ -e $s/prem/unproved ]]; then
		why=$(sed 's/^bkprem: //' "$s/prem/why")
	else
		# what mm0-c judged: the shipped files with ZF's axioms and the pinned defs, then closed sxy_ theorems, the
		# last sxc_bkPrem at the backend theorem's L D
		"$lisp" -I "$runtime" work/SX/cmd/bkprem-check.scm "$s/prem/joined.mm0" "$s/prem/trusted.mm0" "$spec" \
			"$s/bk/joined.mm0" >"$s/prem/check.log" 2>&1 ||
			{ cat "$s/prem/check.log" >&2; err "the premises' judged .mm0 is not sxc_bkPrem over the shipped files" 3; }
		proved=1
		premises=$(grep '^  - hS: ' <<<"$premises") || err "no hS among the premises of sxc_bk_e2e" 3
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
	echo "$me: premises proved: hL hD hJ hT hH, as sxy_premises: sxc_bkPrem L D (for sxc_bk_e2eP) in $keep/prem/joined.mm0"
	echo "$me:   checked by: mm0-c $keep/prem/proof.mmb < $keep/prem/joined.mm0, read back in $keep/prem/check.log"
else
	echo "$me: premises not proved here: $why"
fi
echo "$me: premises left:"
echo "$premises"
echo "$me: wrote $out ($(wc -c <"$out") octets)"
