#!/usr/bin/env bash
# Small core texts as ELFs with the collector, by core-elf.scm: they do what they do without it, 1 needs it to stay in its memory, and
# frontend/lisp/self/compile.scm of the tree SELF gives the same ELFs
# Usage: core-collector.sh [YA-ELAB [SELF]]
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
self=${2:-$PWD}
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "core-collector: $*" >&2; exit 1; }
source frontend/lisp/tests/limited.sh
[[ -z ${2:-} || -f $self/frontend/lisp/self/compile.scm ]] || fail "no frontend/lisp/self/compile.scm in $self"

# built TEXT: as $dir/arena and as $dir/collector
built() {
	printf '%s\n' "$1" >"$dir/core"
	"$lisp" -I elab -I . frontend/lisp/tests/core-elf.scm "$dir/core" "$dir/arena" || fail "$1 is not compiled"
	"$lisp" -I elab -I . frontend/lisp/tests/core-elf.scm --collector "$dir/core" "$dir/collector" || fail "$1 is not compiled with the collector"
	chmod +x "$dir/arena" "$dir/collector"
	[[ -f $self/frontend/lisp/self/compile.scm ]] || return 0
	(cd "$self" && "$lisp" -I elab -I . frontend/lisp/self/compile.scm amd64 "$dir/core" "$dir/self") || fail "$1 is not compiled by compile.scm"
	cmp "$dir/collector" "$dir/self" || fail "$1: another ELF than that of compile.scm"
}
# run ELF: its exit status, and in $dir/peak the most KiB of real memory that it had
run() {
	limited_to 2G 60 python3 -c 'if True:
		import resource, subprocess, sys
		got = subprocess.run(sys.argv[1:2], stdin=subprocess.DEVNULL, timeout=60).returncode
		open(sys.argv[2], "w").write(str(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
		sys.exit(got if got >= 0 else 128 - got)' "$1" "$dir/peak" >"$dir/out" 2>"$dir/err"
}
count=0
# ends STATUS OUT ERR TEXT: both ELFs of TEXT end with STATUS and write just OUT and ERR, in the format of printf
ends() {
	local e got
	built "$4"
	for e in arena collector; do
		got=0
		run "$dir/$e" || got=$?
		[[ $got == "$1" ]] || fail "$4: $e: exit $got, not $1"
		printf "$2" | cmp - "$dir/out" || fail "$4: $e: other output"
		printf "$3" | cmp - "$dir/err" || fail "$4: $e: other messages"
	done
	count=$((count + 1))
}
ends 0 '' '' "(define main (typed (#quote pure) (#quote 0)))"
ends 0 'Hi\n' '' "(define main (typed (#quote op) (cons (#quote write) (cons (#quote #u8(72 105 10)) (#quote ())))))"
ends 1 '' 'error: wrong value\n' "(define main (car (#quote ())))"
# a product outside of the integers
ends 2 '' '' "(define main (typed (#quote pure) (* (#quote 32768) (#quote 16384))))"

# garbage in each round, and a list from before it that is written at the end
ends 0 'Hi\n' '' "(define keep (#lambda (x) (cons x (cons (+ x (#quote 33)) (cons (#quote 10) (#quote ()))))))
(define rounds (#lambda (n l) (#if (eq? n (#quote 0)) l (rounds (- n (#quote 1)) (car (cons l n))))))
(define main (typed (#quote op) (cons (#quote write) (cons (list->bytevector (rounds (#quote 3000000) (keep (#quote 72)))) (#quote ())))))"
limit=$((256 * 1024))
run "$dir/arena" && (($(<"$dir/peak") > limit)) || fail "the program with garbage has only $(<"$dir/peak") KiB without the collector"
run "$dir/collector" && (($(<"$dir/peak") <= limit)) || fail "the program with garbage has $(<"$dir/peak") KiB with the collector"
echo "core-collector: 3,000,000 rounds of garbage in $(($(<"$dir/peak") / 1024)) MiB"
if [[ -f $self/frontend/lisp/self/compile.scm ]]; then same="the ELFs of compile.scm"; else same="no compile.scm in $self to compare with"; fi
echo "core-collector: $count texts as ELFs, $same: OK"
