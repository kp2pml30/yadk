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

# the sweep after the proof leaves the theorems that the run used, whatever the limit, as a later step takes them from
# the cache; the next one, with no run left, removes them
theorems() { find "$s/cache/elab/theorem" -type f ! -name '.*' | wc -l; }
status=0
YA_ELAB_CACHE=$s/cache YA_ELAB_CACHE_MIB=0 sx >"$s/swept.log" 2>&1 || status=$?
ended swept "$status" 0 OK
(($(theorems) > 0)) || fail 'swept: the theorems of the run are gone'
printf '%s\n' '(import (core file) (core main) (prefix (tests steps logic) logic:))' '(define F (proof-file "elab/tests/steps/logic.mm0"))' \
	'(import-unit F logic:F)' '(define main (proof-main F))' >"$s/small.scm"
# without its counter a sweep is due
rm -- "$s/cache/elab/theorem/.sweep-count"
(
	source <(grep -E '^(export PATH|runtime|libraries)=' "$prove")
	YA_ELAB_CACHE_MIB=0 ya-elab -I "$libraries" -I elab "$s/small.scm" check --base "$PWD" --cache "$s/cache"
) >"$s/small.log" 2>&1 || { cat "$s/small.log" >&2; fail 'the run after'; }
[[ $(theorems) == 0 ]] || fail "swept: $(theorems) theorems left after the run"

flock --no-fork "$s/keep/.lock" sleep 600 &
holder=$!
while free "$s/keep"; do sleep 0.05; done
status=0
sx >"$s/held.log" 2>&1 || status=$?
ended held "$status" 2 'in use by another run'
[[ -s $s/demo.out ]] || fail 'held: a refused run deleted OUT'
status=0
"$prove" sx-prem elab/tests/sx/data/mods/ex.sxv 9 5 --keep "$s/keep" >"$s/held-prem.log" 2>&1 || status=$?
ended held-prem "$status" 2 'in use by another run'
kill "$holder"
wait "$holder" 2>/dev/null || true
free "$s/keep" || fail 'the lock of a killed process is held'

# mm0-c, which rejects with 255, given a damaged MMB: a failure, not a signal's end
mkdir "$s/bin" "$s/tmp"
cat >"$s/bin/mm0-c" <<'END'
#!/usr/bin/env bash
head -c 1000 "$1" >"$1.damaged"
exec "$MM0C" "$1.damaged"
END
chmod +x "$s/bin/mm0-c"
status=0
(
	# what ya-prove sets
	source <(grep -E '^(export PATH|runtime|libraries)=' "$prove")
	export runtime libraries MM0C=$(command -v mm0-c) PATH=$s/bin:$PATH
	bash "$runtime/../cmd/driver/sx.sh" cmd/demo.scm "$s/demo.in" "$s/demo.out" --keep "$s/keep"
) >"$s/rejected.log" 2>&1 || status=$?
ended rejected "$status" 1 'mm0-c does not accept the proof'
ended rejected "$status" 1 '!signal'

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
# start NAME [OPTION...]: a run of --long in the background, pid; not by sx, which would be a shell between
start() {
	local name=$1
	shift
	# a job in the background ignores INT unless job control gives it a group of its own
	set -m
	TMPDIR=$s/tmp "$prove" sx cmd/demo.scm "$s/demo.in" "$s/demo.out" --long "$@" >"$s/$name.log" 2>&1 &
	pid=$!
	set +m
}
# nothing NAME: nothing is left of run NAME, which was pid
nothing() {
	[[ -z $(systemctl --user list-units --no-legend "ya-prove-sx-$pid-*") ]] || fail "$1: its scope lives"
	! there "$s"/tmp/* "$s"/demo.out.* || fail "$1: files are left"
}
# there FILE...: whether any is there, as a glob without a match is not
there() {
	local f
	for f in "$@"; do [[ ! -e $f ]] || return 0; done
	return 1
}
for signal in TERM INT; do
	for keep in keep temporary; do
		name=stopped-$signal-$keep
		rm -f -- "$s/keep/prove.log"
		options=()
		[[ $keep != keep ]] || options=(--keep "$s/keep")
		start "$name" "${options[@]}"
		# the prover has started
		until there "$s/keep/prove.log" "$s"/tmp/*/prove.log || ! kill -0 "$pid" 2>/dev/null; do sleep 0.02; done
		kill -"$signal" "$pid"
		status=0
		wait "$pid" || status=$?
		ended "$name" "$status" "$([[ $signal == TERM ]] && echo 143 || echo 130)" 'goes on'
		free "$s/keep" || fail "$name: its processes live"
		nothing "$name"
	done
done
# at any moment of the start, when the scope is not made yet or its shell sets no trap yet
for i in {1..40}; do
	start early
	sleep "0.0$((10 + i))"
	kill -TERM "$pid"
	wait "$pid" 2>/dev/null || true
	nothing "early, 0.0$((10 + i)) s"
done
echo 'ok: driver: early'
status=0
# less than ya-elab needs to start
YA_PROVE_MEMORY=12M sx --long >"$s/memory.log" 2>&1 || status=$?
((status > 128)) || { cat "$s/memory.log" >&2; fail "memory: status $status"; }
ended memory "$status" "$status" 'goes on'
free "$s/keep" || fail 'memory: its processes live'
