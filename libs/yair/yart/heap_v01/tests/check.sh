#!/usr/bin/env bash
# The heap in ELFs and WASM modules of the baseline compiler: cases.myair as a program of 1 thread, driver.myair with several threads by random numbers,
# pages.myair for the memory that a collection needs, turns.myair for a maker that has to wait for another thread
# Usage: check.sh [YA-ELAB [BASELINE [SEEDS [TURNS]]]], where BASELINE is the compiler, else it is built. With a wasmtime as WASMTIME or in the PATH
set -euo pipefail
source "$(dirname "$0")/../../../../../elab/limited.sh"
limit_script 8G "$@"
lisp=${1:-ya-elab} seeds=${3:-4} turns=${4:-50000} wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../../../.."
ulimit -c 0
heap=libs/yair/yart/heap_v01
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "heap_v01: $*" >&2; exit 1; }
expand() { "$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$1"; }
all_of() { local p; for p; do wait "$p" || fail "a build ends with $?"; done; }

baseline=${2:-$dir/baseline}
if [[ -z ${2:-} ]]; then
	expand "$dir/baseline.yair" $heap/classes.myair backend/baseline/{parts,arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair
	"$lisp" -I elab -I . cmd/yc.scm "$dir/baseline.yair" "$baseline"
	chmod +x "$baseline"
fi

# in place of the file of the platform. NAME PLATFORM STEPS GREYS BARRIER GOAL CHECK-MASK
config() {
	local linux=0
	[[ $2 != linux_amd64 ]] || linux=1
	cat >"$dir/$1.config" <<-END
		(define reserves $linux)
		(define zeroed $linux)
		(define steps $3)
		(define greys $4)
		(define step-objects 4)
		(define least-goal $6)
		(define grown 3)
		(define barrier $5)
		(define check-mask $7)
		(macro (heap-wait th) (jump driver-wait (th)))
	END
}
pages() { [[ $1 == linux_amd64 ]] || echo libs/yair/freelist/freelist.myair; echo "libs/yair/yart/pages/$1.myair"; }
# NAME PLATFORM FILE ...: a program or module
build() {
	expand "$dir/$1.yair" "${@:3}" $(pages "$2")
	"$lisp" -I elab -I . $heap/tests/records.scm "$dir/$1.yair" "$2" "$dir/$1.0"
	"$baseline" <"$dir/$1.0" >"$dir/$1" 2>"$dir/$1.err" || fail "$1 is refused: $(<"$dir/$1.err")"
	chmod +x "$dir/$1"
}
driver() { config "$@"; build "$1" "$2" "$dir/$1.config" $heap/{classes,tests/driver,heap,threads}.myair; }
pids=()
for p in linux_amd64 wasip1; do
	expand "$dir/$p.yair" $heap/{$p,classes,heap}.myair $(pages $p) & pids+=($!)
	build cases-$p $p $heap/{$p,classes,tests/cases,heap,threads}.myair & pids+=($!)
done
build pages linux_amd64 $heap/{linux_amd64,classes,tests/pages,heap,threads}.myair & pids+=($!)
all_of "${pids[@]}"
pids=()
driver steps linux_amd64 1 3 1 '#x80000' 1023 & pids+=($!)
driver every linux_amd64 1 64 1 '#x40000' 15 & pids+=($!)
driver whole linux_amd64 0 0 1 '#x80000' 1023 & pids+=($!)
driver no-barrier linux_amd64 1 3 0 '#x80000' 1023 & pids+=($!)
driver module wasip1 1 3 1 '#x80000' 1023 & pids+=($!)
driver module-whole wasip1 0 7168 1 '#x400000' 1023 & pids+=($!)
config turns linux_amd64 0 64 1 '#x10000' 0
build turns linux_amd64 "$dir/turns.config" $heap/{classes,tests/turns,heap,threads}.myair & pids+=($!)
all_of "${pids[@]}"

for p in linux_amd64 wasip1; do cmp "$dir/$p.yair" $heap/$p.yair || fail "write $heap/$p.yair again, see README.md"; done
# the program finds these by their numbers
[[ $(grep -o '^(block [^ ]*' $heap/linux_amd64.yair | head -21 | cut -d' ' -f2 | tr '\n' ' ') == "no-program heap-start heap-make heap-make-plain $(printf 'heap-keep-%s ' {0..16})" ]] ||
	fail "heap-start, heap-make, heap-make-plain and heap-keep-0 to 16 have to be the blocks from 1 on"

# STATUS INPUT COMMAND ...
expect() {
	local got=0
	limited_to 1G 60 "${@:3}" <<<"$2" || got=$?
	((got == $1)) || fail "$(basename "${*: -1}") with $2: exit $got, not $1"
}
run_module=("$wasmtime" -W max-memory-size=300000000)
for case in 0 1 2 3 5 6 7 8; do expect 0 $case "$dir/cases-linux_amd64"; done
# little memory, so that there is an end
for case in 4 9; do (ulimit -v 300000 && expect 0 $case "$dir/cases-linux_amd64"); done
for case in {0..9}; do expect 0 $case "${run_module[@]}" "$dir/cases-wasip1"; done
expect 0 "" "$dir/pages"
for case in 0 1; do expect 0 $case "$dir/turns"; done
for ((seed = 1; seed <= seeds; seed++)); do
	for name in steps every whole; do expect 0 "$seed $turns" "$dir/$name"; done
	for name in module module-whole; do expect 0 "$seed $turns" "${run_module[@]}" "$dir/$name"; done
done
got=0
limited_to 1G 60 "$dir/no-barrier" <<<"1 200000" 2>/dev/null || got=$?
((got != 0)) || fail "nothing is lost without the barrier"
echo "heap_v01: 10 cases and $seeds seeds of $turns turns, ELFs and modules: OK"
