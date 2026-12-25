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
"$lisp" -I elab -I . frontend/myair/tests/unchanged.scm example/yair/*.yair elab/tests/yair-text/ops.yair backend/collector/tests/*.yair frontend/lisp/lower/runtime.yair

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

# the expander gives the same octets as ever. Only the programs here: the others have hashes that change with each edit of theirs
(cd "$dir" && sha256sum --check --quiet) <<-'END' || fail "other octets than before; if a program here has changed, so does its hash"
	0fce690e0de335e2ac90b4831c81ddeb11e6f13ee1b896406001a826faab0136  forms.yair
	3750101a83f5dbae39530a513d9634eba5b4966d75819526c02c5054a3025c73  machine.yair
	e3f2c879724402ec0fe5f3e18b6725c73e1ac8cce3e7809d06e3b742a56c12e3  names.yair
	e97753d046df5f7d559e9679f9db59ac7fa87198695017091240dbe73bb90a18  sort.yair
END

# the example of the README
sed -n '/^## Open Declarations/,/^## Procedures/s/^\t//p' frontend/myair/README.md >"$dir/example.myair"
[[ -s $dir/example.myair ]] || fail "no example in the README"
expand "$dir/example.myair" >/dev/null || fail "the example of the README is refused"

# the parts of open declarations, with the files in 3 orders, each with its own numbers
open() {
	local files=("${@/#/frontend/myair/tests/open/}")
	expand "${files[@]/%/.myair}" >"$dir/open.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/open.yair" "$dir/open"
	chmod +x "$dir/open"
	"$dir/open" || fail "the check $? of $* fails"
	expand --notes "${files[@]/%/.myair}" >"$dir/notes"
	grep -E "^\((enum op|table|struct state|block (start|next|row-end) )" "$dir/notes" >"$dir/numbers"
	diff - "$dir/numbers" || fail "other numbers of $*"
}
open start core int list <<-'END'
	(enum op (end 0) (number 1) (twice 2) (add 3))
	(struct state.core 600 (depth 0 8) (frame 8 48) (table 56 32) (items 88 512))
	(struct state.int 9 (total 600 8) (seen 608 1))
	(struct state.list 64 (last 616 1) (pad 617 7) (count 624 8) (frame 632 48))
	(struct state 680 (core 0 600) (int 600 9) (list 616 64))
	(table rows op (end row-end) (number row-number) (twice row-twice) (add row-add))
	(block start 0)
	(block next 4)
	(block row-end 6)
END
open start core list int <<-'END'
	(enum op (end 0) (twice 1) (number 2) (add 3))
	(struct state.core 600 (depth 0 8) (frame 8 48) (table 56 32) (items 88 512))
	(struct state.list 64 (last 600 1) (pad 601 7) (count 608 8) (frame 616 48))
	(struct state.int 9 (total 664 8) (seen 672 1))
	(struct state 680 (core 0 600) (list 600 64) (int 664 9))
	(table rows op (end row-end) (twice row-twice) (number row-number) (add row-add))
	(block start 0)
	(block next 4)
	(block row-end 6)
END
open start list int core <<-'END'
	(enum op (end 0) (twice 1) (number 2) (add 3))
	(struct state.list 64 (last 0 1) (pad 1 7) (count 8 8) (frame 16 48))
	(struct state.int 9 (total 64 8) (seen 72 1))
	(struct state.core 600 (depth 80 8) (frame 88 48) (table 136 32) (items 168 512))
	(struct state 680 (list 0 64) (int 64 9) (core 80 600))
	(table rows op (end row-end) (twice row-twice) (number row-number) (add row-add))
	(block start 0)
	(block next 12)
	(block row-end 14)
END
echo "myair: programs as ELFs: OK"
