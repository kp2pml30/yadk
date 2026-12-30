#!/usr/bin/env bash
# The baseline compiler as an ELF against `bl-image` of backend/amd64-baseline, after `ol-program` for programs with objects, octet for octet
# Usage: check.sh [YA-ELAB [COUNT [SEED [all]]]], with a wasmtime as WASMTIME or in the PATH
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 8G "$@"
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "baseline: $*" >&2; exit 1; }

# NAME PARTS: the compiler with this parts.myair
build() {
	local src=backend/baseline
	"$lisp" -I elab -I . frontend/myair/main.scm "$2" "$src"/{arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair libs/yair/yart/heap_v01/classes.myair >"$dir/$1.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/$1.yair" "$dir/$1"
	chmod +x "$dir/$1"
}
build baseline backend/baseline/parts.myair
sed -E 's/^(\(define [a-z]+-share(-large|-wasm)?).*/\1 1)/' backend/baseline/parts.myair >"$dir/tight.myair"
cmp -s "$dir/tight.myair" backend/baseline/parts.myair && fail "no other share"
build tight "$dir/tight.myair"

mkdir "$dir/cases"
"$lisp" -I . backend/baseline/tests/bottom.scm "$dir/cases" "${2:-150}" "${3:-1}" "${@:4:1}"
count=0 full=0 records=0 early=0
# N X FILE: the records with the octet X at the start of the word N of the header
word() { head -c $(($1 * 8)) "$3"; printf '%b' "\\x0$2"; tail -c +$(($1 * 8 + 2)) "$3"; }
for f in "$dir"/cases/*.in; do
	want=0 got=0
	[[ -s ${f%.in}.want ]] || want=1
	"$dir/baseline" <"$f" >"$dir/out" 2>"$dir/err" || got=$?
	((got == want)) || fail "exit $got, not $want, for $(basename "$f")"
	cmp "$dir/out" "${f%.in}.want" || fail "other octets for $(basename "$f")"
	[[ -s $dir/err ]] && ((want == 0)) && fail "a reason for $(basename "$f")"
	[[ $want == 0 || $(<"$dir/err") =~ ^[0-9a-f]{16}$ ]] || fail "no reason for $(basename "$f")"
	[[ ! -e ${f%.in}.why ]] || cmp "$dir/err" "${f%.in}.why" || fail "another reason for $(basename "$f")"
	if [[ -e ${f%.in}.low ]]; then
		low=0 got=0
		[[ -s ${f%.in}.low ]] || low=1
		{ head -c 24 "$f"; printf '\x01'; tail -c +26 "$f"; } | "$dir/baseline" >"$dir/out" 2>"$dir/err" || got=$?
		# what only `bl-image` refuses may be refused here too: blocks that aren't there, slots whose place no record holds
		if ((got == 1 && low == 0 && want == 1)); then early=$((early + 1)); else
			((got == low)) || fail "exit $got, not $low, for the records of $(basename "$f")"
			cmp "$dir/out" "${f%.in}.low" || fail "other records for $(basename "$f")"
			records=$((records + 1))
		fi
	fi
	count=$((count + 1))
	# as a fast ELF: refused if and only if it is refused otherwise
	got=0
	word 6 1 "$f" | "$dir/baseline" >"$dir/out" 2>/dev/null || got=$?
	((got == want)) || fail "exit $got, not $want, for $(basename "$f") as a fast one"
	[[ -n ${first:-} || $want != 0 ]] || first=$f
	# with too small an arena: the same or refused
	got=0
	"$dir/tight" <"$f" >"$dir/out" 2>/dev/null || got=$?
	((got <= 1)) || fail "exit $got of the tight arena for $(basename "$f")"
	if ((got == 0)); then cmp "$dir/out" "${f%.in}.want" || fail "other octets in the tight arena for $(basename "$f")"; fi
	((got == want)) || full=$((full + 1))
done
((full > 0)) || fail "no arena is full"
((records > early)) || fail "only $records programs as records, $early refused"
# fast ELFs do what the others do
mkdir "$dir/fast"
python3 backend/baseline/tests/fast.py "$dir/baseline" "$dir/fast" $((${2:-150} * 12)) "${3:-1}000000"
broken=0
# another flag, something in the last word of the header, and marks in an op, which only the compiler itself may set
marked() { head -c 65 "$1"; printf '\x01'; tail -c +67 "$1"; }
refuses() { local got=0; "$dir/baseline" >/dev/null 2>&1 || got=$?; ((got == 1)) || fail "exit $got for $1"; }
word 6 2 "$first" | refuses "another flag"
word 7 1 "$first" | refuses "a word behind the flag"
marked "$first" | refuses "an op with a mark"
marked "$first" >"$dir/marked"
word 6 1 "$dir/marked" | refuses "an op with a mark in a fast one"
for f in "$dir"/cases/*.broken; do
	got=0
	"$dir/baseline" <"$f" >"$dir/out" 2>/dev/null || got=$?
	((got <= 1)) || fail "exit $got for $(basename "$f")"
	broken=$((broken + 1))
done
mkdir "$dir/lisp"
"$BASH" backend/baseline/tests/lisp.sh "$lisp" "$dir/baseline" "$dir/lisp" "$([[ -n ${4:-} ]] && echo 30 || echo 0)" "${3:-1}"
YA_ELAB=$lisp BASELINE=$dir/baseline backend/baseline/lisp.sh backend/baseline/hello.scm "$dir/hello" "$dir/hello.d" 2>/dev/null || fail "lisp.sh ends with $?"
[[ $("$dir/hello") == "Hello, world!" ]] || fail "hello.scm: other output"
[[ -s $dir/hello.d/rank-2 && -s $dir/hello.d/rank-1 && -s $dir/hello.d/rank-0 ]] || fail "no records of hello.scm as text"
YA_ELAB=$lisp BASELINE=$dir/baseline backend/baseline/lisp.sh backend/baseline/tests/arithmetic.scm "$dir/arithmetic" 2>/dev/null || fail "lisp.sh ends with $?"
"$dir/arithmetic" | cmp - <(
	printf '%s: %s %s %s\n' '17 5' 85 3 2 '-17 5' -85 -3 -2 '17 -5' -85 -3 2 '-17 -5' 85 3 -2 '5 17' 85 0 5 '-5 17' -85 0 -5 '5 -17' -85 0 5 '-5 -17' 85 0 -5 \
		'536870911 1' 536870911 536870911 0 '-536870911 1' -536870911 -536870911 0 '536870911 -1' -536870911 -536870911 0 '-536870911 -1' 536870911 536870911 0 \
		'23170 23170' 536848900 1 0 '-23170 23170' -536848900 -1 0 '23170 -23170' -536848900 -1 0 '-23170 -23170' 536848900 1 0 '-536870912 1' -536870912 -536870912 0
	echo 0
	printf '%s: %s %s %s\n' '18446744073709551617 536870912' 9903520314283042199729864704 34359738368 1 '-18446744073709551617 536870912' -9903520314283042199729864704 -34359738368 -1 '18446744073709551617 -536870912' -9903520314283042199729864704 -34359738368 1 \
		'-18446744073709551617 -536870912' 9903520314283042199729864704 34359738368 -1 '-536870913 -1' 536870913 536870913 0
) || fail "arithmetic.scm: other output"
programs=frontend/lisp/tests/programs
for name in eqv symbols strings; do
	YA_ELAB=$lisp BASELINE=$dir/baseline backend/baseline/lisp.sh "$programs/$name.scm" "$dir/$name" 2>/dev/null || fail "$name: lisp.sh ends with $?"
	"$dir/$name" | cmp - "$programs/$name.out" || fail "$name.scm: other output"
done
"$lisp" -I . frontend/lisp/expand/main.scm --called-lambdas frontend/lisp/library/{list,io}.scm backend/baseline/hello.scm >"$dir/hello.core"
# integers of all sizes against Python, as an ELF and as a module
python3 frontend/lisp/tests/integers.py "${3:-1}" 300 400 "$dir/integers.in" "$dir/integers.want" "$dir/constants.scm"
python3 frontend/lisp/tests/bits.py "${3:-1}" 1000 400 "$dir/bits.in" "$dir/bits.want"
for name in integers bits; do
	YA_ELAB=$lisp BASELINE=$dir/baseline backend/baseline/lisp.sh "$programs/$name.scm" "$dir/$name" 2>/dev/null || fail "$name: lisp.sh ends with $?"
	YA_ELAB=$lisp BASELINE=$dir/baseline backend/baseline/lisp.sh --wasm "$programs/$name.scm" "$dir/$name.wasm" 2>/dev/null || fail "$name: lisp.sh --wasm ends with $?"
	"$dir/$name" <"$dir/$name.in" | cmp - "$dir/$name.want" || fail "$name.scm: other output"
	"${WASMTIME:-wasmtime}" "$dir/$name.wasm" <"$dir/$name.in" | cmp - "$dir/$name.want" || fail "$name.scm as a module: other output"
done
# more integer constants than 1 function of a module has room for
for to in 0 3; do
	platform=linux_amd64
	((to == 0)) || platform=wasip1
	"$lisp" -I elab -I . backend/baseline/records.scm make "$dir/hello.core" "libs/yair/yart/heap/$platform.yair" "$dir/hello.2" $( ((to == 0)) || echo wasm)
	python3 backend/baseline/tests/many-constants.py "$dir/hello.2" 250000 "$to" "$dir/many.2"
	"$dir/baseline" <"$dir/many.2" >"$dir/many.$to" || fail "many constants, output $to: refused"
done
chmod +x "$dir/many.0"
[[ $("$dir/many.0") == "Hello, world!" && $("${WASMTIME:-wasmtime}" "$dir/many.3") == "Hello, world!" ]] || fail "many constants: other output"
YA_ELAB=$lisp BASELINE=$dir/baseline backend/baseline/lisp.sh $programs/files.scm "$dir/files" 2>/dev/null || fail "lisp.sh ends with $?"
mkdir "$dir/in"
: >"$dir/in/closed"
chmod 0 "$dir/in/closed"
(cd "$dir/in" && printf 'from stdin' | "$dir/files" 2>/dev/null) | cmp - $programs/files.out || fail "files.scm: other output"
"$BASH" backend/baseline/tests/wasm.sh "$lisp" "$dir/baseline" "$dir/tight" "$dir" "${2:-150}" "${3:-1}"
"$BASH" backend/baseline/tests/floats.sh "$lisp" "$dir/baseline" "$dir" 4000 "${3:-1}"
"$BASH" backend/baseline/tests/atomics.sh "$lisp" "$dir/baseline" "$dir"
echo "baseline: $count programs, $full of them refused by a small arena, and $broken broken ones: OK"
