#!/usr/bin/env bash
# The MMB `check --out FILE.mmb` writes from the proofs in memory against the one made of the same
# run's MMU, byte for byte: with --strip mm0-rs's, with its index mmu-mmb.scm's, which mm0-c accepts.
# With no cache, on a fresh one and on that again, with 1 job and with 3, it is the same
#   ya-elab/out/direct-mmb.sh MMU MM0 PROOF-FILE [ARG]...    MMU the run's, MM0 joined; LISP, MM0_RS, MM0_C
set -euo pipefail
mmu=$(realpath "$1") mm0=$(realpath "$2") proof=$3
shift 3
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() {
	printf 'direct MMB: %s\n' "$@" >&2
	exit 1
}

# direct JOBS NAME [ARG]...: the proof file's MMB in NAME.mmb
direct() {
	local jobs=$1 name=$2
	shift 2
	YA_LISP_JOBS=$jobs "$LISP" "$proof" check --out "$s/$name.mmb" "$@" >"$s/$name.log" 2>&1 || fail "$name:" "$(tail -5 "$s/$name.log")"
}

timeout 1200 taskset -c 0 "$MM0_RS" compile -q -s "$mmu" "$s/rs.mmb" >"$s/rs.log" 2>&1 || fail "mm0-rs:" "$(tail -5 "$s/rs.log")"
"$LISP" "$(dirname "$0")/../mmu-mmb.scm" "$mmu" "$s/ours.mmb" || fail 'mmu-mmb.scm failed'
direct 1 plain "$@"
cmp "$s/plain.mmb" "$s/ours.mmb" || fail 'differs from the one mmu-mmb.scm makes of the MMU'
for jobs in 1 3; do
	for run in cold warm; do
		direct $jobs $run-$jobs --cache "$s/cache-$jobs" "$@"
		cmp "$s/$run-$jobs.mmb" "$s/plain.mmb" || fail "$run, $jobs jobs: another MMB"
	done
	! grep '^cache: ' "$s/warm-$jobs.log" | grep -v ' hits, 0 misses$' || fail "warm, $jobs jobs: units elaborated again"
done
direct 1 strip --cache "$s/cache-1" --strip "$@"
cmp "$s/strip.mmb" "$s/rs.mmb" || fail "stripped, differs from mm0-rs's"
"$MM0_C" "$s/plain.mmb" <"$mm0" >"$s/c.log" 2>&1 || fail "mm0-c:" "$(tail -5 "$s/c.log")"
echo "direct MMB of $(basename "$proof"): mmu-mmb.scm's of the MMU, stripped mm0-rs's, cold and warm, with 1 job and 3; accepted by mm0-c"
