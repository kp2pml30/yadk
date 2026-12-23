#!/usr/bin/env bash
# The machine that gives ya-lisp its meaning against ya-lisp itself, on the programs of cases.scm and on random ones
# Usage: diff.sh [YA-LISP [SEED [COUNT [JOBS]]]]
set -euo pipefail
lisp=${1:-ya-lisp} seed=${2:-1} count=${3:-300} jobs=${4:-1}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
"$lisp" -I . frontend/lisp/tests/diff.scm "$dir" "$seed" "$count"
# shellcheck disable=SC2016
find "$dir" -name '*.scm' -print0 | sort -zV | xargs -0 -P "$jobs" -I{} bash -c '
	f=${2%.scm} code=0
	timeout 20 "$1" "$2" >"$f.out" 2>"$f.err" || code=$?
	# the 2 ways in which its compiler fails, both in `differences` of cases.scm: the program did not run
	if grep -q "carry-simple-recursion: variable lambda\|closurize: unknown exp type" "$f.err"; then
		echo "$f" >>"$3/refused"
	else
		{ echo "$code"; cat "$f.out"; } >"$f.got"
		cmp -s "$f.got" "$f.want" || echo "$f" >>"$3/failed"
	fi' _ "$lisp" {} "$dir"
[[ ! -e $dir/refused ]] || echo "$(wc -l <"$dir/refused") programs that the compiler of ya-lisp fails on"
if [[ -s $dir/failed ]]; then
	# the smallest programs that differ
	while read -r f; do echo "$(wc -c <"$f.scm") $f"; done <"$dir/failed" | sort -n | sed -n '1,8s/^[0-9]* //p' | while read -r f; do
		printf '%s\n\twant %s\n\tgot %s\n' "$(tail -n 1 "$f.scm")" "$(tr '\n' ' ' <"$f.want")" "$(cat "$f.got" "$f.err" | tr '\n' ' ' | head -c 300)"
	done
	echo "$(wc -l <"$dir/failed") programs differ" >&2
	exit 1
fi
echo "$(find "$dir" -name '*.want' | wc -l) programs: OK"
