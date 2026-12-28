#!/usr/bin/env bash
# The baseline compiler as an ELF against `bl-image` of backend/amd64-baseline, after `ol-program` for programs with objects, octet for octet
# Usage: check.sh [YA-ELAB [COUNT [SEED [all]]]]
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
	"$lisp" -I elab -I . frontend/myair/main.scm "$2" "$src"/{arena,start,alone,main,loop,amd64,objects,lisp}.myair >"$dir/$1.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/$1.yair" "$dir/$1"
	chmod +x "$dir/$1"
}
build baseline backend/baseline/parts.myair
# the proofs are about the blocks of the 1 program with the reader in front, where those from `compiled` on are the same
both=(backend/baseline/{parts,arena,start}.myair frontend/lisp/reader/compile.myair backend/baseline/{main,loop,amd64,objects,lisp}.myair
	frontend/lisp/reader/{parts,arena,main,text,records,forms}.myair)
"$lisp" -I elab -I . frontend/myair/main.scm "${both[@]}" >"$dir/both.yair"
from_compiled() { sed -n '/^(block compiled /,$p' "$1"; }
from_compiled "$dir/baseline.yair" >"$dir/blocks"
[[ -s $dir/blocks ]] || fail "no block compiled"
cmp "$dir/blocks" <(from_compiled "$dir/both.yair" | head -c "$(stat -c %s "$dir/blocks")") || fail "the blocks of the compiler are others with the reader in front"
[[ $(sed '/^(block compiled /,$d' "$dir/baseline.yair" | grep -c '^(block ') == $(sed '/^(block compiled /,$d' "$dir/both.yair" | grep -c '^(block ') ]] ||
	fail "the blocks of the compiler have other numbers with the reader in front"
"$lisp" -I . -I elab backend/baseline/tests/blocks.scm "$dir/both.yair" "${both[@]}" || fail "the blocks in the proofs are others: write them with --write"
"$lisp" -I elab -I . backend/baseline/tests/push.scm
sed -E 's/^(\(define [a-z]+-share(-large)?) .*/\1 1)/' backend/baseline/parts.myair >"$dir/tight.myair"
cmp -s "$dir/tight.myair" backend/baseline/parts.myair && fail "no other share"
build tight "$dir/tight.myair"

mkdir "$dir/cases"
"$lisp" -I . backend/baseline/tests/bottom.scm "$dir/cases" "${2:-150}" "${3:-1}" "${@:4:1}"
count=0 full=0 records=0 early=0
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
	# with too small an arena: the same or refused
	got=0
	"$dir/tight" <"$f" >"$dir/out" 2>/dev/null || got=$?
	((got <= 1)) || fail "exit $got of the tight arena for $(basename "$f")"
	if ((got == 0)); then cmp "$dir/out" "${f%.in}.want" || fail "other octets in the tight arena for $(basename "$f")"; fi
	((got == want)) || full=$((full + 1))
done
((full > 0)) || fail "no arena is full"
((records > early)) || fail "only $records programs as records, $early refused"
broken=0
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
) || fail "arithmetic.scm: other output"
echo "baseline: $count programs, $full of them refused by a small arena, and $broken broken ones: OK"
