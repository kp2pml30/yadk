#!/usr/bin/env bash
# The expander of M-YAIR: blocks of runtime.yair written with macros, texts that it refuses with line and reason (refused.txt, where @ is
# the end of a line), and programs as ELFs
# Usage: check.sh [YA-ELAB]. tests/spans.myair needs the baseline compiler and is a program of its tests/klass.sh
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

# conditions behind each other are a deep nest, whose text grows linearly
{
	echo '(block go ((x (bv 64)))'
	for i in {1..400}; do echo "(when (= x $i) (linux_amd64_exit 1))"; done
	echo '(linux_amd64_exit 0))'
} >"$dir/deep.myair"
expand "$dir/deep.myair" >"$dir/deep.yair"
(($(stat -c %s "$dir/deep.yair") < 100000)) || fail "400 conditions give $(stat -c %s "$dir/deep.yair") octets of text"

# names FORM ITEMS: those of the blocks that come out, with the declaration FORM and ITEMS more
names() {
	printf '%s\n' "$1" "(macro (set-up x) (any-write-octets 64 x 0 1))" "(macro (twice x) (loop up ((i 0)) (when (< i 2) (set-up x) (up (+ i 1)))))" \
		"(block go ((o any) a) $2 (when (= a 1) (set-up o)) (twice o) (if (= a 2) (set-up o) (twice o)) (linux_amd64_exit a))" >"$dir/made.myair"
	expand "$dir/made.myair" | sed -n 's/^(block \([^ ]*\).*/\1/p' | xargs
}
more="(let b (+ (* a 8) 3)) (any-write-octets 64 o 0 (+ b 1))"
[[ $(names "" "") == "go go+16 go-up+3 go-up+12 go+10" ]] || fail "other names without stable-names: $(names "" "")"
stable=$(names "(stable-names)" "")
[[ $stable == "go go+4 go-up+1 go-up+3 go+2" ]] || fail "other names with stable-names: $stable"
[[ $(names "(stable-names)" "$more") == "$stable" ]] || fail "an expression changes the names: $(names "(stable-names)" "$more")"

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
