#!/usr/bin/env bash
# The machine that gives ya-lisp its meaning against ya-lisp itself, on the programs of cases.scm and on random ones
# Usage: diff.sh [YA-LISP [SEED [COUNT [JOBS]]]]
set -euo pipefail
lisp=${1:-ya-lisp} seed=${2:-1} count=${3:-300} jobs=${4:-1}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
"$lisp" -I . frontend/lisp/tests/names.scm
"$lisp" -I . frontend/lisp/tests/texts.scm
"$lisp" -I . frontend/lisp/tests/read-diff.scm "$seed" $((count * 10)) frontend/lisp/*/*.scm
"$lisp" -I . frontend/lisp/tests/readers.scm 3 $((count * 10)) frontend/lisp/*/*.scm
"$lisp" -I . frontend/lisp/tests/diff.scm "$dir" "$seed" "$count"
# Per program: N.want has the status, how it ends and the output; N.said, where the meaning fixes it, all of stderr; N.full, that
# stdout takes nothing; N.random, that it is a random one
# shellcheck disable=SC2016
find "$dir" -name '*.scm' -print0 | sort -zV | xargs -0 -P "$jobs" -I{} bash -c '
	f=${2%.scm} code=0
	if [[ -e $f.full ]]; then
		timeout 20 "$1" "$2" >/dev/full 2>"$f.err" || code=$?
		: >"$f.out"
	else
		timeout 20 "$1" "$2" >"$f.out" 2>"$f.err" || code=$?
	fi
	case $(head -n 1 "$f.err") in
		"") [[ -s $f.err ]] && end=other || end=quiet ;;
		"error: cannot load "* | "error: "*" does not define a procedure main") end=load ;;
		"error: carry-simple-recursion: variable lambda "* | "error: closurize: unknown exp type: "*) end=compiler ;;
		"error: "*) end=error ;;
		*) end=other ;;
	esac
	{ echo "$code $end"; cat "$f.out"; } >"$f.got"
	# the 2 ways in which its compiler fails, both in `differences` of cases.scm: the program did not run
	if [[ -e $f.random && $code == 1 && $end == compiler && ! -s $f.out ]]; then
		echo "$f" >>"$3/refused"
	elif ! cmp -s "$f.got" "$f.want" || { [[ -e $f.said ]] && ! cmp -s "$f.err" "$f.said"; }; then
		echo "$f" >>"$3/failed"
	fi' _ "$lisp" {} "$dir"
lines() { if [[ -e $1 ]]; then wc -l <"$1"; else echo 0; fi; }
refused=$(lines "$dir/refused") random=$(find "$dir" -name '*.random' | wc -l) all=$(find "$dir" -name '*.scm' | wc -l)
if [[ -s $dir/failed ]]; then
	# the smallest programs that differ
	while read -r f; do echo "$(wc -c <"$f.scm") $f"; done <"$dir/failed" | sort -n | sed -n '1,8s/^[0-9]* //p' | while read -r f; do
		said=''
		[[ ! -e $f.said ]] || said=$(<"$f.said")
		printf '%s\n\twant %s %s\n\tgot %s\n' "$(tail -n 1 "$f.scm")" "$(tr '\n' ' ' <"$f.want")" "$said" "$(cat "$f.got" "$f.err" | tr '\n' ' ' | head -c 300)"
	done
	echo "$(lines "$dir/failed") programs differ" >&2
	exit 1
fi
if ((refused * 4 > random)); then
	echo "the compiler of ya-lisp fails on $refused of $random random programs, too many to say anything" >&2
	exit 1
fi
echo "$((all - refused)) programs: OK; $refused of $random random ones not run, as the compiler of ya-lisp fails on them"
