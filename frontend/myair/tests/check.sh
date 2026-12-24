#!/usr/bin/env bash
# The expander of M-YAIR: blocks of runtime.yair written with macros, texts that it refuses with line and reason (refused.txt, where @ is
# the end of a line), and programs as ELFs
# Usage: check.sh [YA-ELAB]
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "myair: $*" >&2; exit 1; }
expand() { "$lisp" -I elab -I . frontend/myair/main.scm "$@"; }

"$lisp" -I elab -I . frontend/myair/tests/runtime.scm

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
for f in example/yair/*.yair; do
	expand "$f" >"$dir/once.yair"
	expand "$dir/once.yair" | cmp - "$dir/once.yair"
done

build() {
	expand "frontend/myair/tests/$1.myair" >"$dir/$1.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/$1.yair" "$dir/$1"
	chmod +x "$dir/$1"
}
build forms
"$dir/forms" || fail "the check $? of forms.myair fails"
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
