#!/usr/bin/env bash
# The SX compiler for the bottom subset (bootstrap/sx-compiler/src/sx/main.scm): its export to MM0, its backend against the
# CPU, programs against ya-lisp, what a program does with stdin, stdout and a full arena, and the compiler compiling itself
# Usage: sxelf.sh YA-ELAB SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$(realpath "$2")/sxelf
cd "$(dirname "$0")/../.."
mkdir -p "$s"
ulimit -c 0
fail() { echo "sxelf: $*" >&2; exit 1; }
# its exit status is WANT
ends() {
	local want=$1 got=0
	shift
	"$@" || got=$?
	[[ $got == "$want" ]] || fail "exit $got, not $want: $*"
}

"$lisp" -I . -I elab elab/tests/sxelf/export.scm
for backend in amd64-bootstrap amd64-baseline; do
	mkdir -p "$s/$backend"
	python3 -I elab/tests/sxelf/cpu.py "$lisp" "$s/$backend" "$backend"
done

"$lisp" -I . -I elab/tests/sx elab/tests/sxelf/progs.scm "$s" >"$s/cases"
n=0 refused= full= right=
while read -r name want; do
	if [[ $want == refused ]]; then
		# arenas below that of the sweep that the compiler takes
		[[ $name == sweep-* && -z $full$right ]] || fail "$name: refused"
		refused=1
		continue
	fi
	chmod +x "$s/$name.elf"
	got=0
	printf abc | timeout 10 "$s/$name.elf" >"$s/$name.out" || got=$?
	if [[ $want == sweep ]]; then
		# the arena is full until it is large enough
		[[ $got != 2 || -z $right ]] || fail "$name: full, but a smaller arena was not"
		[[ $got != 2 ]] || full=2
		[[ $got != 0 ]] || right=1
		want=$([[ -n $right ]] && echo 0 || echo 2)
	fi
	[[ $got == "$want" ]] || fail "$name: exit $got, not $want"
	case $name:$got in
		rev:*) want=cba ;;
		*:0) want=abc ;;
		*) want= ;;
	esac
	[[ $(<"$s/$name.out") == "$want" ]] || fail "$name: wrong output"
	((++n))
done <"$s/cases"
[[ -n $refused && -n $full && -n $right ]] || fail "the sweep needs arenas refused, full and large enough"
((n >= 22)) || fail "only $n cases"

export YA_ELAB=$lisp
cmd/sxelf.sh cmd/sx/cat.scm cat main "$s/cat"
cmd/sxelf.sh cmd/sx/cat.scm cat main "$s/cat-small" 16
# more than a pipe holds, both ways, and short reads
head -c 200000 "$lisp" >"$s/big"
"$s/cat" <"$s/big" | cmp - "$s/big"
{ head -c 100 "$s/big"; sleep 0.1; tail -c +101 "$s/big"; } | "$s/cat" | { sleep 0.1; cmp - "$s/big"; }
[[ -z $("$s/cat" </dev/null) ]] || fail "output for no input"
ends 2 "$s/cat-small" <"$s/big" >"$s/out"
[[ ! -s $s/out ]] || fail "output although the arena is full"
ends 3 "$s/cat" <"$s/big" >&-
ends 3 "$s/cat" <"$s/big" >/dev/full
ends 3 "$s/cat" <&- >"$s/out"
ends 3 "$s/cat" <"$s" >"$s/out"
[[ ! -s $s/out ]] || fail "output although reading failed"
# the reader is gone: the signal, or the error if that is ignored
ends 141 bash -c '"$1" <"$2" | :; exit "${PIPESTATUS[0]}"' _ "$s/cat" "$s/big"
ends 3 bash -c 'trap "" PIPE; "$1" <"$2" | :; exit "${PIPESTATUS[0]}"' _ "$s/cat" "$s/big"
# no room for the arena
ends 3 bash -c 'ulimit -v 1000000; exec "$1"' _ "$s/cat" </dev/null

cmd/sxelf.sh bootstrap/sx-compiler/src/sx/main.scm sx-top-main sxc-main "$s/stage1" 32 "$s/self.in"
"$s/stage1" <"$s/self.in" >"$s/stage2"
cmp "$s/stage1" "$s/stage2"
"$s/stage1" <"$s/rev.in" | cmp - "$s/rev.elf"
ends 1 "$s/stage1" </dev/null
head -c -1 "$s/self.in" >"$s/cut.in"
ends 1 "$s/stage1" <"$s/cut.in"
# Core that is no program: function 2 returning 5, then with 1 thing wrong. Octets in hex, with the end `e 14`
core() { printf "$(printf '\\x%s' "$@" e 14)" | "$s/stage1" >"$s/core.elf"; }
ends 0 core 3 5 b 1
ends 1 core 0 5 4 9 0 b 1 # a function that is not there
ends 1 core 0 5 0 5 4 2 0 b 1 # 2 arguments to a function of 1
ends 1 core 0 5 2 0 5 5 2 0 2 0 b 1 # a call that goes on in a cFun
ends 1 core 3 6 b 1 # a variable not bound
ends 1 core 3 4 b 1 # the frame
ends 1 core 3 6 7 6 2c 1 b 1 # a constant that is not there
ends 1 core 3 5 c 0 # function 2 a cBack
ends 1 core 1 2 1 d 7 3 5 b 1 # a constant made of itself
# an arena of 2^47 octets
{ cat "$s/cut.in"; printf '\57'; } >"$s/huge.in"
ends 1 "$s/stage1" <"$s/huge.in"
# a control: another program gives another ELF
{ head -c -1 "$s/self.in"; printf '\37'; } | "$s/stage1" >"$s/other"
if cmp -s "$s/stage1" "$s/other"; then fail "another arena, the same ELF"; fi
echo "sxelf: OK, $n programs, the compiler compiles itself to $(stat -c %s "$s/stage1") octets"
