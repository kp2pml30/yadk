#!/usr/bin/env bash
# The expander of M-YAIR: blocks of runtime.yair written with macros, texts that it refuses with line and reason (refused.txt, where @ is
# the end of a line), and programs as ELFs
# Usage: check.sh [YA-ELAB]
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 8G "$@"
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "myair: $*" >&2; exit 1; }
expand() { "$lisp" -I elab -I . frontend/myair/main.scm "$@"; }

"$lisp" -I elab -I . frontend/myair/tests/runtime.scm
ways() { "$lisp" -I elab -I . frontend/myair/tests/ways.scm "$@"; }
ways
for bad in missing repeat malformed width nonparam stale lost cycle overlap late op; do
	if ways "$bad" >"$dir/out" 2>"$dir/err" || ! grep -q "^error: myair" "$dir/err"; then fail "loop ways: $bad"; fi
done

for number in $'|is-list\nis-dotted|' '|123|'; do
	if printf '(block start (t) (loop again (t) (invariant (ways (carry t %s))) (again)))\n' "$number" |
		"$lisp" -I elab -I . frontend/myair/tests/loopnotes.scm again /dev/stdin >"$dir/out" 2>"$dir/err" || ! grep -q "^error: myair" "$dir/err"; then
		fail "unsafe loop number: $number"
	fi
done

both=(backend/baseline/{parts,arena,start}.myair frontend/lisp/reader/compile.myair backend/baseline/{main,loop,amd64,objects,lisp}.myair
	frontend/lisp/reader/{parts,arena,main,text,records,forms}.myair)
"$lisp" -I elab -I . frontend/myair/tests/loopnotes.scm wait-elements "${both[@]}" >"$dir/notes"
cmp "$dir/notes" frontend/lisp/reader/proof/loopnotes.scm
"$lisp" -I elab -I . frontend/myair/tests/reader-ways.scm
expand "${both[@]}" >"$dir/both.yair"
"$lisp" -I . -I elab backend/baseline/tests/blocks.scm "$dir/both.yair" "${both[@]}"

count=0 wrong=0
while IFS=$'\t' read -r want text; do
	printf '%s\n' "${text//@/$'\n'}" >"$dir/refused.myair"
	if expand "$dir/refused.myair" >"$dir/out" 2>"$dir/err" || [[ $(<"$dir/err") != "error: $dir/refused.myair:$want" ]]; then
		echo "myair: $text gives $(head -c 300 "$dir/err"), not $want" >&2
		wrong=$((wrong + 1))
	fi
	count=$((count + 1))
done <frontend/myair/tests/refused.txt
((wrong == 0)) || fail "$wrong of $count texts are not refused as they should"
echo "myair: $count texts are refused with their lines"

# without macros nothing changes
"$lisp" -I elab -I . frontend/myair/tests/unchanged.scm example/yair/*.yair elab/tests/yair-text/ops.yair backend/collector/tests/*.yair frontend/lisp/lower/runtime.yair

build() {
	expand "frontend/myair/tests/$1.myair" >"$dir/$1.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/$1.yair" "$dir/$1"
	chmod +x "$dir/$1"
}
for p in forms names; do
	build "$p"
	"$dir/$p" || fail "the check $? of $p.myair fails"
done
build sort
for n in 0 1 2 1000 4096; do
	head -c "$n" frontend/myair/expand.scm >"$dir/in"
	[[ $(stat -c %s "$dir/in") == "$n" ]]
	got=0
	"$dir/sort" <"$dir/in" >"$dir/out" || got=$?
	((got == n % 256)) || fail "sort: exit $got for $n octets"
	od -An -v -tu1 -w1 "$dir/in" | sort -n | cmp - <(od -An -v -tu1 -w1 "$dir/out")
done
expand frontend/myair/tests/arena.myair frontend/myair/tests/machine.myair >"$dir/machine.yair"
"$lisp" -I elab -I . cmd/yc.scm "$dir/machine.yair" "$dir/machine"
chmod +x "$dir/machine"
"$dir/machine" || fail "the check $? of machine.myair fails"
expand --notes frontend/myair/tests/arena.myair frontend/myair/tests/machine.myair | grep "^(lowering" | cmp - <(printf "(lowering double 1 3 (3))\n(lowering triple 2 6 (2 0 6))\n")
echo "myair: programs as ELFs: OK"
