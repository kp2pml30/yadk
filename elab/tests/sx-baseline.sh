#!/usr/bin/env bash
# The baseline compiler of SX (frontend/sx/baseline) against ya-lisp and the meaning of its input, on the host and as ELFs
# through backend/object and the backend, 1 of them the YAIR compiler
# Usage: sx-baseline.sh YA-ELAB SCRATCH
set -euo pipefail
source "$(dirname "$0")/../limited.sh"
limit_script 8G "$@"
lisp=$(realpath "$1")
s=$(realpath "$2")/sx-baseline
cd "$(dirname "$0")/../.."
mkdir -p "$s"
ulimit -c 0
fail() { echo "sx-baseline: $*" >&2; exit 1; }
# its exit status is WANT
ends() {
	local want=$1 got=0
	shift
	"$@" || got=$?
	[[ $got == "$want" ]] || fail "exit $got, not $want: $*"
}
octets() { printf "$(printf '\\x%x' "$@")"; }

"$lisp" -I . -I elab/tests/sx elab/tests/sx-baseline/run.scm 2000
"$lisp" -I . elab/tests/sx-baseline/stack.scm
"$lisp" -I . elab/tests/sx-baseline/elf.scm "$s" yc-main cat rev sum spin | grep -v '^ '
"$lisp" -I . -I elab/tests/sx elab/tests/sx-baseline/cases.scm "$s" >"$s/cases"
chmod +x "$s"/*.elf

# KIND: the exits of its sweep so far. No room for the heap or the stack is exit 2 until there is enough
declare -A exits=()
n=0
while read -r name want; do
	got=0
	printf abc | timeout 10 "$s/$name.elf" >"$s/out" || got=$?
	if [[ $want == sweep ]]; then
		exits[${name%-*}]+=$got
		want=$got
	fi
	[[ $got == "$want" ]] || fail "$name: exit $got, not $want"
	[[ $(<"$s/out") == "$([[ $got != 0 ]] || echo abc)" ]] || fail "$name: wrong output"
	((++n))
done <"$s/cases"
[[ ${exits[heap]} =~ ^2+0+$ && ${exits[stack]} =~ ^2+0+$ ]] || fail "sweeps: heap ${exits[heap]}, stack ${exits[stack]}"
((n >= 30)) || fail "only $n cases"

# more than a pipe holds, both ways, and short reads
head -c 200000 "$lisp" >"$s/big"
"$s/cat.elf" <"$s/big" | cmp - "$s/big"
{ head -c 100 "$s/big"; sleep 0.1; tail -c +101 "$s/big"; } | "$s/cat.elf" | { sleep 0.1; cmp - "$s/big"; }
"$s/cat.elf" </dev/null | cmp - /dev/null
printf abc | "$s/rev.elf" | cmp - <(printf cba)
# the sum of the octets modulo 2^24, a call deep for each
octets 255 255 255 1 >"$s/in"
"$s/sum.elf" <"$s/in" | cmp - <(octets 254 2 0)
sum=$(od -An -v -tu1 "$s/big" | awk '{ for (i = 1; i <= NF; i++) s += $i } END { print s }')
"$s/sum.elf" <"$s/big" | cmp - <(octets $((sum & 255)) $((sum >> 8 & 255)) $((sum >> 16 & 255)))
# a loop of 1044480 turns
octets 255 | "$s/spin.elf" | cmp - <(octets 7)
ends 1 "$s/spin.elf" </dev/null
ends 3 "$s/cat.elf" <"$s/big" >&-
ends 3 "$s/cat.elf" <"$s/big" >/dev/full
ends 3 "$s/cat.elf" <&- >"$s/out"
ends 3 "$s/cat.elf" <"$s" >"$s/out"
[[ ! -s $s/out ]] || fail "output although reading failed"
# the heap has room for a small input, not for a large one
head -c 300 "$s/big" | "$s/heap-16.elf" | cmp - <(head -c 300 "$s/big")
ends 2 "$s/heap-16.elf" <"$s/big" >"$s/out"
[[ ! -s $s/out ]] || fail "output although the heap is full"
# the reader is gone: the signal, or the error if that is ignored
ends 141 bash -c '"$1" <"$2" | :; exit "${PIPESTATUS[0]}"' _ "$s/cat.elf" "$s/big"
ends 3 bash -c 'trap "" PIPE; "$1" <"$2" | :; exit "${PIPESTATUS[0]}"' _ "$s/cat.elf" "$s/big"
# no room for the arena
ends 3 bash -c 'ulimit -v 1000000; exec "$1"' _ "$s/cat.elf" </dev/null

# a large program, the YAIR compiler: the same octets as in ya-lisp
"$lisp" -I . cmd/yc.scm example/yair/sum.yair "$s/sum.lisp"
"$s/yc-main.elf" <example/yair/sum.yair | cmp - "$s/sum.lisp"
echo "sx-baseline: OK"
