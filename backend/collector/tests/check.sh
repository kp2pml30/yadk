#!/usr/bin/env bash
# The collector on Linux amd64: graph.yair with random inputs against the machine with objects, full.yair at the end of memory, long.yair
# with long objects. Each with a collection at every `ref_new`, with some and with few
# Usage: check.sh [YA-ELAB [COUNT]]
set -euo pipefail
lisp=${1:-ya-elab} count=${2:-3}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "collector: $*" >&2; exit 1; }
tests=backend/collector/tests
for ((i = 0; i < count; i++)); do head -c 8 /dev/urandom >"$dir/$i.in"; done
"$lisp" -I elab -I . "$tests/wants.scm" "$tests/graph.yair" "$dir" "$count"
"$lisp" -I elab -I . "$tests/numbered.scm" "$tests/graph.yair" || fail "the words of blocks"
# the last: a growth with no room for the word at the end of the free part in the half
for policy in "0 63" "65536 1" "1048575 1"; do
	read -r grow shift <<<"$policy"
	for name in graph full long; do
		"$lisp" -I elab -I . "$tests/elf.scm" yair 1048576 "$grow" "$shift" "$tests/$name.yair" "$dir/$name.elf"
		chmod +x "$dir/$name.elf"
	done
	for ((i = 0; i < count; i++)); do
		timeout 60 "$dir/graph.elf" <"$dir/$i.in" >"$dir/got" || fail "graph, $policy: exit $?, input $(od -An -tx1 "$dir/$i.in")"
		cmp "$dir/$i.want" "$dir/got" || fail "graph, $policy: another sum, input $(od -An -tx1 "$dir/$i.in")"
	done
	for name in full long; do timeout 120 "$dir/$name.elf" || fail "$name, $policy: exit $?"; done
	# no address space for the halves: every `ref_new` of something takes its second target
	got=0
	(ulimit -v 1024; exec "$dir/graph.elf" <"$dir/0.in" >"$dir/got") || got=$?
	[[ $got == 2 && ! -s $dir/got ]] || fail "graph without memory, $policy: exit $got"
done
echo "collector: OK"
