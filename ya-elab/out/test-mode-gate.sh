#!/usr/bin/env bash
# The 3 values of YA_MMB in the gates' shared functions (proof-gate.sh), on a proof of 5 declarations:
# each gives an MMB mm0-c accepts and the same stripped bytes, and the index ya-elab writes is pinned
# but with mm0-rs; any other value is refused
#   ya-elab/out/test-mode-gate.sh    LISP, MM0_RS, MM0_C
set -euo pipefail
cd "$(dirname "$0")/../.."
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
lisp=$LISP rs=(timeout 1200 taskset -c 0 "$MM0_RS") c=$MM0_C
proof=ya-elab/unnamed-hyp.scm model=ya-elab/out/demo/unnamed.mm0
sed 's/(a -> a) -> b/(b -> b) -> a/' $model >"$s/wrong.mm0"

fail() {
	printf 'YA_MMB: %s\n' "$@" >&2
	exit 1
}

# returns CODE COMMAND...
returns() {
	local code=0 want=$1
	shift
	"$@" || code=$?
	((code == want)) || fail "$YA_MMB: $* returned $code, not $want"
}

"$lisp" $proof check --out "$s/reference.mmu" >/dev/null
"${rs[@]}" compile -q -s "$s/reference.mmu" "$s/reference.mmb"
for YA_MMB in direct ours mm0-rs; do
	# a label in the environment is not a call's
	export TL=mine
	source ya-elab/proof-gate.sh
	mkdir "$s/$YA_MMB"
	run=$s/$YA_MMB/run
	"$lisp" $proof check --out "$run.$out_format" >/dev/null
	returns 0 judge "$run" $model
	[[ $YA_MMB != direct || ! -e $run.mmu ]] || fail 'direct: an MMU was made'
	returns 0 strip_mmb "$run"
	cmp "$run.stripped.mmb" "$s/reference.mmb" || fail "$YA_MMB: other stripped bytes"
	returns 0 same_again "$run" "$lisp" $proof check
	returns 1 judge "$run" "$s/wrong.mm0"
	((judge_status == 255)) || fail "$YA_MMB: mm0-c exit $judge_status on another theorem"
	# the pins, with the index of direct: a name changed in the index of an MMB is found but by mm0-rs
	[[ $YA_MMB != direct ]] || (cd "$s/direct" && sha256sum run.stripped.mmb run.mmb) >"$s/pin"
	returns 0 pinned "$s/$YA_MMB" "$s/pin" run.stripped.mmb run.mmb
	cp "$run.mmb" "$s/good.mmb"
	perl -0777 -pi -e 's/\0hyp2\0/\0hyq2\0/ or die "no name in the index"' "$run.mmb"
	returns $([[ $YA_MMB == mm0-rs ]] && echo 0 || echo 1) pinned "$s/$YA_MMB" "$s/pin" run.stripped.mmb run.mmb 2>"$s/log"
	[[ $YA_MMB != direct ]] || returns 1 same_again "$run" "$lisp" $proof check >"$s/log" 2>&1
	mv "$s/good.mmb" "$run.mmb"
	head -n 1 "$s/pin" | sed 's/^./g/' >"$s/wrong-pin"
	returns 1 pinned "$s/$YA_MMB" "$s/wrong-pin" run.stripped.mmb 2>"$s/log"
	returns 1 pinned "$s/$YA_MMB" /dev/null run.stripped.mmb 2>"$s/log"
	# no proof: each converter's failure, and a run that writes something else
	printf '(theorem bad' >"$run-bad.mmu"
	out_format=mmu returns 2 judge "$run-bad" $model
	cp "$run.stripped.mmb" "$run-bad.mmb"
	returns 1 strip_mmb "$run-bad" 2>"$s/log"
	grep -Fq 'not an MMB with an index' "$s/log" || fail "$YA_MMB: a stripped MMB was stripped"
	echo stale >"$run.$out_format"
	returns 1 same_again "$run" "$lisp" $proof check >"$s/log" 2>&1
done
for mode in mmb mm0-c 'direct ours'; do
	code=0
	YA_MMB=$mode bash -c 'source ya-elab/proof-gate.sh; echo sourced' >"$s/log" 2>&1 || code=$?
	[[ $code == 2 && $(<"$s/log") == "YA_MMB is direct, ours or mm0-rs, not $mode" ]] || fail "$mode: exit $code" "$(<"$s/log")"
done
echo 'YA_MMB: direct, ours and mm0-rs give the same stripped MMB, judged alike; another value is refused'
