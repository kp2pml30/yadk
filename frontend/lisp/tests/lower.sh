#!/usr/bin/env bash
# The primitives of the compiled Lisp (primitives.scm), its programs against the machine of the dialect (lower.scm), and a few of
# them as ELFs (lower-elf.scm)
# Usage: lower.sh [YA-ELAB [SEED [COUNT]]]
set -euo pipefail
lisp=${1:-ya-elab} seed=${2:-1} count=${3:-300}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
ulimit -c 0
fail() { echo "lower: $*" >&2; exit 1; }
"$lisp" -I elab -I . frontend/lisp/tests/primitives.scm "$dir"
chmod +x "$dir/text.elf"
got=0
"$dir/text.elf" 2>"$dir/err" || got=$?
[[ $got == 1 && $(<"$dir/err") == "error: λ on Linux" ]] || fail "text.elf: exit $got: $(<"$dir/err")"
"$lisp" -I elab -I . frontend/lisp/tests/lower-elf.scm "$dir"
chmod +x "$dir"/*.elf
# N STATUS: program N ends with STATUS, and leaves its output in $dir/out and $dir/err
ends() {
	local got=0
	timeout 60 "$dir/$1.elf" <"$dir/in" >"$dir/out" 2>"$dir/err" || got=$?
	[[ $got == "$2" ]] || fail "ELF $1: exit $got, not $2"
}
as() { head -c "$1" /dev/zero | tr '\0' A; }
seq 40000 >"$dir/in"
ends 0 0 && cmp "$dir/in" "$dir/out"
ends 1 1 && [[ $(<"$dir/out") == A && $(<"$dir/err") == "error: no such thing" ]] || fail "ELF 1: other output"
ends 2 0 && [[ $(<"$dir/out") == "(300000 . 0)" ]] || fail "ELF 2: other output"
ends 3 2 && [[ ! -s $dir/out ]] || fail "ELF 3: other output"
n=4
for size in 65536 65537 200000; do
	ends "$n" 0 && as "$size" | cmp - "$dir/out"
	n=$((n + 1))
done
echo "lower: $n ELFs: OK"
"$lisp" -I elab -I . frontend/lisp/tests/lower.scm "$seed" "$count"
