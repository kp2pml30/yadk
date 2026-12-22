#!/usr/bin/env bash
# How the runs of `ya-prove sx` and `ya-prove sx-prem` end: a directory of --keep is 1 run's at a time, free once it
# is dead; a killed step ends the run with its signal's status, a failed one with 1; and stopping `sx --long`, or
# running out of its memory, leaves none of its processes. The part on --long needs systemd's user manager.
# YA_PROVE is the ya-prove to run, else the flake's
set -euo pipefail
cd "$(dirname "$0")/../.."
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
fail() { echo "FAIL: driver: $*" >&2; exit 1; }
# ended NAME STATUS WANTED TEXT: run NAME ended as WANTED and says TEXT, or not when TEXT starts with !
ended() {
	[[ $2 == "$3" ]] || { cat "$s/$1.log" >&2; fail "$1: status $2, not $3"; }
	if [[ $4 == !* ]]; then ! grep -qF -- "${4#!}" "$s/$1.log" || fail "$1 says ${4#!}"; else grep -qF -- "$4" "$s/$1.log" || { cat "$s/$1.log" >&2; fail "$1 does not say $4"; }; fi
	echo "ok: driver: $1"
}
# free DIR: no process holds DIR
free() { flock -n "$1/.lock" true; }

echo 20 >"$s/demo.in"
sx() { "$prove" sx cmd/demo.scm "$s/demo.in" "$s/demo.out" --keep "$s/keep" "$@"; }
status=0
sx >"$s/first.log" 2>&1 || status=$?
ended first "$status" 0 OK

flock --no-fork "$s/keep/.lock" sleep 600 &
holder=$!
while free "$s/keep"; do sleep 0.05; done
status=0
sx >"$s/held.log" 2>&1 || status=$?
ended held "$status" 2 'in use by another run'
status=0
"$prove" sx-prem elab/tests/sx/data/mods/ex.sxv 9 5 --keep "$s/keep" >"$s/held-prem.log" 2>&1 || status=$?
ended held-prem "$status" 2 'in use by another run'
kill "$holder"
wait "$holder" 2>/dev/null || true
free "$s/keep" || fail 'the lock of a killed process is held'

if ! systemctl --user is-system-running >/dev/null 2>&1 && [[ $(systemctl --user is-system-running 2>/dev/null) != degraded ]]; then
	echo 'driver: no systemd user manager, --long not checked'
	exit 0
fi
sx --long >"$s/long.log" 2>&1 || fail "long: $(<"$s/long.log")"
ended long 0 0 '!goes on'
status=0
echo '(' >"$s/demo.in"
sx --long >"$s/long-fails.log" 2>&1 || status=$?
ended long-fails "$status" 1 '!goes on'
echo 20 >"$s/demo.in"
for signal in TERM INT; do
	name=stopped-$signal
	rm -f -- "$s/keep/prove.log"
	# a job in the background ignores INT unless job control gives it a group of its own
	set -m
	# not by the function, which would be a shell between
	"$prove" sx cmd/demo.scm "$s/demo.in" "$s/demo.out" --keep "$s/keep" --long >"$s/$name.log" 2>&1 &
	pid=$!
	set +m
	# the prover has started
	until [[ -e $s/keep/prove.log ]] || ! kill -0 "$pid" 2>/dev/null; do sleep 0.05; done
	kill -"$signal" "$pid"
	status=0
	wait "$pid" || status=$?
	ended "$name" "$status" "$([[ $signal == TERM ]] && echo 143 || echo 130)" 'goes on'
	free "$s/keep" || fail "$name: its processes live"
done
status=0
# less than ya-elab needs to start
YA_PROVE_MEMORY=12M sx --long >"$s/memory.log" 2>&1 || status=$?
((status > 128)) || { cat "$s/memory.log" >&2; fail "memory: status $status"; }
ended memory "$status" "$status" 'goes on'
free "$s/keep" || fail 'memory: its processes live'
