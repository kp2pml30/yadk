#!/usr/bin/env bash
# The collector on Linux amd64: graph.yair and arith.yair with random inputs against the machine with objects, full.yair at the end of
# memory, long.yair with long objects. Each with a collection at every `ref_new`, with some and with few
# Usage: check.sh [YA-ELAB [COUNT]]
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 8G "$@"
lisp=${1:-ya-elab} count=${2:-3}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "collector: $*" >&2; exit 1; }
tests=backend/collector/tests
for name in graph arith; do
	mkdir "$dir/$name"
	for ((i = 0; i < count; i++)); do head -c 8 /dev/urandom >"$dir/$name/$i.in"; done
	"$lisp" -I elab -I . "$tests/wants.scm" "$tests/$name.yair" "$dir/$name" "$count"
done
"$lisp" -I elab -I . "$tests/numbered.scm" "$tests/graph.yair" || fail "the words of blocks"
# the last: a growth with no room for the word at the end of the free part in the half
for policy in "0 63" "65536 1" "1048575 1"; do
	read -r grow shift <<<"$policy"
	for name in graph arith full long; do
		"$lisp" -I elab -I . "$tests/elf.scm" yair 1048576 "$grow" "$shift" "$tests/$name.yair" "$dir/$name.elf"
		chmod +x "$dir/$name.elf"
	done
	for name in graph arith; do
		for ((i = 0; i < count; i++)); do
			in=$dir/$name/$i.in
			timeout 60 "$dir/$name.elf" <"$in" >"$dir/got" || fail "$name, $policy: exit $?, input $(od -An -tx1 "$in")"
			cmp "$dir/$name/$i.want" "$dir/got" || fail "$name, $policy: another sum, input $(od -An -tx1 "$in")"
		done
	done
	for name in full long; do timeout 120 "$dir/$name.elf" || fail "$name, $policy: exit $?"; done
	# no address space for the halves: every `ref_new` of something takes its second target
	got=0
	(ulimit -v 1024; exec "$dir/graph.elf" <"$dir/graph/0.in" >"$dir/got") || got=$?
	[[ $got == 2 && ! -s $dir/got ]] || fail "graph without memory, $policy: exit $got"
done
echo "collector: OK"
