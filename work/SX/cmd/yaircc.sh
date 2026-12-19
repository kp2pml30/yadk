#!/usr/bin/env bash
# The YAIR entry of the certified compiler, through the backend only: IN.yair (work/SX/cmd/yair.scm's surface) to the
# amd64 ELF OUT. yair.scm translates IN (untrusted) to the backend's blocks L and data D; `ya-prove sx
# work/SX/cmd/bk.scm` proves `sx_cmd_result: p4c_compile_cv L D = sx_ok O`, which mm0-c checks, and writes OUT
# from that theorem. work/SX/cmd/bke2e's `sxc_bk_e2e` turns it into R3's `p4c_refines` for OUT under the premises
# printed as left (Li, Di, O there: the theorem's blocks, data and octets), none of them proved per run.
# Usage: yaircc.sh IN.yair OUT.elf [--keep DIR]
# DIR (default OUT.proof) gets term.in (the translated L and D, to audit) and bk/ (claim.mm0, joined.mm0,
# proof.mmb, logs). Nothing is written unless all succeeds. Exit 1 IN refused, 2 usage, 3 the prover or mm0-c
# refused. YA_ELAB, YA_PROVE: the ya-elab and ya-prove to run, else the flake's
set -euo pipefail
me=yaircc
usage() { echo "usage: $me.sh IN.yair OUT.elf [--keep DIR]" >&2; exit 2; }
err() { echo "$me: error: $1" >&2; exit "$2"; }
(($# == 2 || $# == 4)) || usage
in=$(realpath -e -- "$1") || err "cannot read $1" 1
out=$(realpath -m -- "$2")
keep=$out.proof
if (($# == 4)); then [[ $3 == --keep ]] || usage; keep=$(realpath -m -- "$4"); fi
[[ ! -e $out ]] || err "$out exists" 2
[[ ! -e $keep ]] || err "$keep exists" 2
root=$(realpath "$(dirname "${BASH_SOURCE[0]}")/../../..")
cd "$root"
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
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
mv -- "$s/bk.log" "$s/bk/ya-prove.log"
chmod +x "$s/out.elf"
mv -T -- "$s/out.elf" "$out"
mv -T -- "$s" "$keep"
trap - EXIT
echo "$me: term: $keep/term.in"
echo "$me: theorem: $theorem"
echo "$me: premises left:"
echo "$premises"
echo "$me: wrote $out ($(wc -c <"$out") octets)"
