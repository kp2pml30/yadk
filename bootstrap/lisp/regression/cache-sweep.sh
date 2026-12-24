#!/usr/bin/env bash
# When a run sweeps the cache: 16 runs and 10 minutes after the last sweep that ended, 1 minute on a full disk, at once for a new limit,
# never beside another; and what it keeps
set -euo pipefail

lisp=$(realpath "${1:-$(command -v ya-lisp)}")
scratch=$(mktemp -d)
sweeper=
trap '[[ -z $sweeper ]] || kill -KILL "$sweeper" 2>/dev/null || true; rm -rf -- "$scratch"' EXIT
cd "$scratch"

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

printf '(define (main sys) 0)\n' >main.scm
export YA_LISP_CACHE=$scratch/cache YA_LISP_CACHE_MIB=1
library=cache/lisp/library
entry=$library/00/00/$(printf '%048d' 0)

# run N: N runs beside an old entry over the limit, which a sweep deletes
run() {
	mkdir -p "${entry%/*}"
	truncate -s 2M "$entry"
	touch -d '2 days ago' "$entry"
	for ((i = 0; i < $1; i++)); do
		timeout 20 "$lisp" main.scm || fail "exit status $?"
	done
}
swept() { run "$1"; [[ ! -e $entry ]] || fail "$2: no sweep"; }
kept() { run "$1"; [[ -e $entry ]] || fail "$2: a sweep"; }
# the last sweep ended in 1970
age() { printf '\0\0\0\0\0\0\0\0' | dd of=$library/.sweep-count bs=1 seek=16 conv=notrunc status=none; }

swept 1 'no state'
kept 20 '20 runs at once'
age
swept 1 '21 runs, long after'
age
kept 15 '15 runs, long after'
swept 1 '16 runs, long after'
YA_LISP_CACHE_MIB=0 swept 1 'a new limit'

# the lock that a sweep holds
exec {other}<"$library"
flock -x "$other"
kept 1 'a new limit, beside another sweep'
exec {other}<&-
swept 1 'a new limit, the other sweep done'

# 20,000 old entries, 1 older than those, 1 younger
many=$library/01/00 first=$library/02/00/$(printf '%048d' 0) last=$library/02/00/$(printf '%048d' 1)
fill() {
	mkdir -p "$many" "${first%/*}"
	seq -f "$many/%048.0f" 20000 | xargs truncate -s 1K
	seq -f "$many/%048.0f" 20000 | xargs touch -d '3 days ago'
	truncate -s 1K "$first" "$last"
	touch -d '4 days ago' "$first"
	touch -d '2 days ago' "$last"
}
locked() { ! flock -n "$library" true; }
deleting() { [[ ! -e $first ]]; }
# stopped CONDITION: a run that sweeps those is stopped, as $sweeper, once CONDITION holds
stopped() {
	for _ in {1..20}; do
		fill
		rm -f "$library/.sweep-count"
		"$lisp" main.scm &
		sweeper=$!
		until "$1" || [[ -z $(jobs -pr) ]]; do :; done
		kill -STOP "$sweeper" 2>/dev/null || true
		sleep 0.1
		if locked && [[ -e $last ]]; then return; fi
		kill -KILL "$sweeper" 2>/dev/null || true
		wait "$sweeper" 2>/dev/null || true
	done
	fail "$1: no sweep was stopped in time"
}
resume() { kill -CONT "$sweeper" && wait "$sweeper" || fail 'a stopped sweep'; sweeper=; }

# a process that starts to hold the entries does not wait for a scan
printf '(import (owl toplevel) (ya cache))\n(define (main sys) (if (cache-hold (make-cache (sys-fs sys) (cadr (command-line sys))) (list "lisp" "library")) 0 1))\n' >hold.scm
hold() { YA_LISP_CACHE='' timeout 10 "$lisp" hold.scm "$YA_LISP_CACHE" || fail "$1: exit status $?"; }
hold 'no sweep'
YA_LISP_CACHE_MIB=100 stopped locked
hold 'beside a scan'
resume

# an entry used since the scan stays
export YA_LISP_CACHE_MIB=0
stopped deleting
touch "$last"
resume
[[ -e $last && -z $(ls "$many") ]] || fail 'an entry used since the scan is gone, or another stayed'

# a killed sweep does not count
stopped deleting
kill -KILL "$sweeper"
wait "$sweeper" 2>/dev/null || true
sweeper=
kept 15 '15 runs after a killed sweep'
swept 1 '16 runs after a killed sweep'

# an entry that finds no space makes a sweep due
if unshare -rm true 2>/dev/null; then
	mkdir small t
	printf '(define-library (t x) (import (owl toplevel)) (export x) (begin (define x 0)))\n' >t/x.scm
	printf '(import (owl toplevel) (t x))\n(define (main sys) x)\n' >store.scm
	YA_LISP_CACHE=$scratch/small/cache YA_LISP_CACHE_MIB=1 unshare -rm bash -euo pipefail -c '
		mount -t tmpfs -o size=8m none small
		entry=small/$2 state=small/cache/lisp/library/.sweep-count
		age() { printf "\0\0\0\0\0\0\0\0" | dd of=$state bs=1 seek=16 conv=notrunc status=none; }
		mkdir -p "${entry%/*}"
		"$1" main.scm
		head -c 20M /dev/zero >small/other 2>/dev/null || true
		age
		for _ in {1..5}; do "$1" store.scm; done
		runs=$(($(od -An -t u8 -j 8 -N 8 $state)))
		((runs == 4)) || { echo "full disk, nothing to free: $runs of 5 runs after the last sweep, not 4" >&2; exit 1; }
		rm small/other

		head -c 20M /dev/zero >"$entry" 2>/dev/null || true
		touch -d "2 days ago" "$entry"
		"$1" main.scm
		[[ -e $entry ]] || { echo "full disk: a sweep with nothing to write" >&2; exit 1; }
		"$1" store.scm
		[[ -e $entry ]] || { echo "full disk: a sweep right after another" >&2; exit 1; }
		age
		"$1" store.scm
		[[ ! -e $entry ]] || { echo "full disk: no sweep" >&2; exit 1; }
		"$1" store.scm
		[[ -n $(find small -type f -path "*/library/*" ! -name ".*") ]] || { echo "full disk: no entry after the sweep" >&2; exit 1; }
	' - "$lisp" "$entry"
else
	echo 'cache sweep: no user namespaces, so the full disk is not tested' >&2
fi
echo 'cache sweep OK'
