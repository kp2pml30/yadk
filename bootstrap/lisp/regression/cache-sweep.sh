#!/usr/bin/env bash
# When a run sweeps the cache: 16 runs and 10 minutes after the last sweep, at once for a new limit, never beside another
set -euo pipefail

lisp=$(realpath "${1:-$(command -v ya-lisp)}")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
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
# the last sweep began in 1970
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
echo 'cache sweep OK'
