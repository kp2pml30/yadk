#!/usr/bin/env bash
# cmd/lispc.sh: the programs of example/lisp and one that needs the collector, in wasmtime and on Linux; and what it refuses
# Usage: lispc.sh [YA-ELAB [WASMTIME [COMPILERS]]]: with the compilers in the directory COMPILERS, else with ya-lisp
set -euo pipefail
YA_ELAB=$(command -v -- "${1:-ya-elab}") WASMTIME=$(command -v -- "${2:-wasmtime}")
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
export YA_ELAB WASMTIME YA_LISPC=${3:-$dir/none}
# that ya-lisp compiles is an error only where COMPILERS are given
note='^lispc: '
[[ -z ${3:-} ]] || note='^$'
fail() { echo "lispc: $*" >&2; exit 1; }
source elab/limited.sh
lispc() { timeout 300 cmd/lispc.sh "$@"; }

# ends STATUS OUT ERR COMMAND ...: with stdin as its input
ends() {
	local got=0 status=$1 out=$2 err=$3
	shift 3
	"$@" >"$dir/out" 2>"$dir/err" || got=$?
	[[ $got == "$status" && $(<"$dir/out") == "$out" && $(grep -v "$note" "$dir/err") == "$err" ]] ||
		fail "$*: exit $got, stdout $(head -c 500 "$dir/out"), stderr $(head -c 500 "$dir/err")"
}
# collects COMMAND ...: programs/garbage.scm, in at most 512 MiB of real memory
collects() {
	local got=0
	limited_to 512M 60 "$@" >"$dir/out" 2>"$dir/err" </dev/null || got=$?
	((got != 137)) || fail "$*: more than 512 MiB of memory"
	[[ $got == 0 && $(<"$dir/out") == 'all is what it was' ]] || fail "$*: exit $got, $(head -c 300 "$dir/out" "$dir/err")"
}
queens=$'.Q....\n...Q..\n.....Q\nQ.....\n..Q...\n....Q.\n
..Q...\n.....Q\n.Q....\n....Q.\nQ.....\n...Q..\n
...Q..\nQ.....\n....Q.\n.Q....\n.....Q\n..Q...\n
....Q.\n..Q...\nQ.....\n.....Q\n...Q..\n.Q....\n
4 solutions'
for target in wasm amd64; do
	host=() option=(--target "$target")
	# wasm is what it takes without the option
	[[ $target == amd64 ]] || { host=("$WASMTIME"); option=(); }
	run=(limited "${host[@]}")
	for p in sort queens brackets; do ends 0 '' '' lispc "example/lisp/$p.scm" "$dir/$p" "${option[@]}" </dev/null; done
	[[ $target == amd64 ]] && for p in sort queens brackets; do [[ -x $dir/$p ]] || fail "$p is not executable"; done
	LC_ALL=C sort frontend/lisp/expand/scope.scm >"$dir/sorted"
	ends 0 "$(<"$dir/sorted")" '' "${run[@]}" "$dir/sort" <frontend/lisp/expand/scope.scm
	ends 0 $'\na\nab\nb' '' "${run[@]}" "$dir/sort" < <(printf 'b\nab\n\na')
	ends 0 '' '' "${run[@]}" "$dir/sort" </dev/null
	ends 0 "$queens" '' "${run[@]}" "$dir/queens" </dev/null
	ends 0 '4 pairs' '' "${run[@]}" "$dir/brackets" <<<'(a [b] {c
		()})'
	ends 1 '' 'error: line 2: a ] that ends nothing' "${run[@]}" "$dir/brackets" <<<'(a
		b]'
	ends 1 '' 'error: line 1: no ) for it' "${run[@]}" "$dir/brackets" <<<'(a'
	ends 0 '' '' lispc frontend/lisp/tests/programs/garbage.scm "$dir/garbage" "${option[@]}" </dev/null
	collects "${host[@]}" "$dir/garbage"
	ends 0 '' '' lispc frontend/lisp/tests/programs/streams.scm "$dir/streams" "${option[@]}" </dev/null
	for case in 3: 0:abc; do
		in=${case#*:} got=0
		timeout 60 "${run[@]}" "$dir/streams" < <(printf %s "$in") >"$dir/out" 2>"$dir/err" || got=$?
		[[ $got == "${case%%:*}" && $(<"$dir/out") == "octets: ${#in}" && $(head -n 1 "$dir/err") == 'first 1, then 70000' ]] &&
			[[ $(sed -n 2p "$dir/err" | wc -c) == 70001 && $(wc -l <"$dir/err") == 2 ]] || fail "streams: exit $got, stdout $(<"$dir/out"), stderr $(head -c 300 "$dir/err")"
	done
	echo "lispc: the programs for $target: OK"
done

# refused STATUS ERR ARG ...: and leaves what was in $dir/old
echo old >"$dir/old"
refused() { ends "$1" '' "$2" lispc "${@:3}" </dev/null; [[ $(<"$dir/old") == old ]] || fail "$*: OUT is not the old one"; }
usage='usage: lispc.sh IN.scm OUT [--target wasm|amd64], wasm if not given'
printf '(define main\n\t(print x))\n' >"$dir/bad name.scm"
refused 1 "error: $dir/bad name.scm:2: not bound: x" "$dir/bad name.scm" "$dir/old"
printf "(define x '(1 2))\n(define main (print (eq?\n\t'#let 'a)))\n" >"$dir/let.scm"
refused 1 "error: $dir/let.scm:3: not a datum that the compiler takes: #let" "$dir/let.scm" "$dir/old"
printf '(define a.b (print 1))\n(define main a.b)\n' >"$dir/dot.scm"
refused 1 "error: $dir/dot.scm: the compiler refuses the program behind the expander" "$dir/dot.scm" "$dir/old"
refused 1 "error: cannot read $dir/none.scm" "$dir/none.scm" "$dir/old"
refused 2 "error: cannot write $dir/none/out" example/lisp/sort.scm "$dir/none/out"
refused 2 "error: $dir/dot.scm is the program itself" "$dir/dot.scm" "$dir/dot.scm"
refused 2 "$usage" example/lisp/sort.scm
refused 2 "$usage" example/lisp/sort.scm "$dir/old" --target arm
refused 2 "$usage" example/lisp/sort.scm "$dir/old" --target
[[ -z $(find "$dir" -name '*.??????' ! -name '*.scm') ]] || fail "a file is left beside OUT"
echo "lispc: what it refuses: OK"
