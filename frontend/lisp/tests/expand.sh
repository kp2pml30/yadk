#!/usr/bin/env bash
# The expander of ../expand: small programs by expand.scm; texts it refuses, each with the line and the reason (refused.txt, where @ is
# the end of a line); and the programs of programs/ as ELFs, where the tree LOWER has frontend/lisp/lower
# Usage: expand.sh [YA-ELAB [LOWER [SEED]]]
set -euo pipefail
lisp=${1:-ya-elab} seed=${3:-1}
cd "$(dirname "$0")/../../.."
root=$PWD lower=${2:-$PWD}
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "expand: $*" >&2; exit 1; }
"$lisp" -I . frontend/lisp/tests/expand.scm
"$lisp" -I . frontend/lisp/tests/expand-read.scm "$seed" 20000
library=(frontend/lisp/library/list.scm frontend/lisp/library/io.scm)
expand() { "$lisp" -I . frontend/lisp/expand/main.scm "$@"; }

count=0 wrong=0
while IFS=$'\t' read -r want text; do
	printf '%s\n' "${text//@/$'\n'}" >"$dir/refused.scm"
	if expand --called-lambdas "$dir/refused.scm" >"$dir/out" 2>"$dir/err" || [[ $(<"$dir/err") != "error: $dir/refused.scm:${want/: /: }" ]]; then
		echo "expand: $text gives $(head -c 300 "$dir/err"), not $want" >&2
		wrong=$((wrong + 1))
	fi
	count=$((count + 1))
done <frontend/lisp/tests/refused.txt
((wrong == 0)) || fail "$wrong of $count texts are not refused as they should"
echo "expand: $count texts are refused with their lines: OK"
echo "(define main '(a #let))" >"$dir/let.scm"
[[ $(expand "$dir/let.scm") == '(define main (#quote (a #let)))' ]] || fail "a datum with #let: $(expand "$dir/let.scm" 2>&1 | head -c 300)"

[[ -z ${2:-} || -d $lower/frontend/lisp/lower ]] || fail "no frontend/lisp/lower in $lower"
[[ -d $lower/frontend/lisp/lower ]] || { echo "expand: no frontend/lisp/lower in $lower, so no ELFs"; exit 0; }
source elab/limited.sh
# build NAME: programs/NAME.scm as $dir/NAME
build() {
	expand --called-lambdas "${library[@]}" "frontend/lisp/tests/programs/$1.scm" >"$dir/$1.core"
	(cd "$lower" && "$lisp" -I "$root/elab" -I "$root" -I . "$root/frontend/lisp/tests/core-elf.scm" "$dir/$1.core" "$dir/$1")
	chmod +x "$dir/$1"
}
# ends NAME STATUS OUT ERR: with stdin as its input
ends() {
	local got=0
	limited "$dir/$1" >"$dir/out" 2>"$dir/err" || got=$?
	[[ $got == "$2" && $(<"$dir/out") == "$3" && $(<"$dir/err") == "$4" ]] ||
		fail "$1: exit $got, stdout $(head -c 2000 "$dir/out"), stderr $(head -c 300 "$dir/err")"
}
build words
printf 'a bc  d\n\n e' | ends words 0 $'counting\nlines 2, words 4, octets 11' ''
ends words 1 $'counting\nlines 0, words 0, octets 0' 'error: nothing to count' </dev/null
read -r l w o < <(wc <frontend/lisp/expand/forms.scm)
ends words 0 $'counting\n'"lines $l, words $w, octets $o" '' <frontend/lisp/expand/forms.scm
build calc
programs=frontend/lisp/tests/programs
ends calc 1 "$(<$programs/calc.out)" 'error: 19 bad lines' <$programs/calc.in
for i in 0 1 2; do
	python3 frontend/lisp/tests/calc.py $((seed * 3 + i)) 300 "$dir/in" "$dir/want" "$dir/want-err"
	ends calc "$([[ -s $dir/want-err ]] && echo 1 || echo 0)" "$(<"$dir/want")" "$(<"$dir/want-err")" <"$dir/in"
done
echo "expand: programs as ELFs: OK"
