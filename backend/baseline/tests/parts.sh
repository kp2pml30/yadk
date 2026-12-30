#!/usr/bin/env bash
# parts.myair is what parts.scm writes, and no large input takes more of the arena than its part, as an ELF and, up to 30,000 records, as
# records of each rank and as WASM, where the module counts, for which the code has as much room
# Usage: parts.sh [YA-ELAB [RECORDS [all]]], where `all` prints each run: the shape, the output's kind, octets of the input, then used octets and
# the part of the output, the changes and the open branches, for 64 of the input
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 8G "$@"
lisp=${1:-ya-elab} records=${2:-1000} all=${3:-}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "parts: $*" >&2; exit 1; }
src=backend/baseline
sources=($src/{loop,amd64,wasm,objects,lisp}.myair libs/yair/yart/heap_v01/classes.myair)

"$lisp" -I elab -I . $src/parts.scm $src/{arena,main}.myair "${sources[@]}" >"$dir/parts.myair"
cmp "$dir/parts.myair" $src/parts.myair || fail "write parts.myair again: parts.scm $src/{arena,main,loop,amd64,wasm,objects,lisp}.myair libs/yair/yart/heap_v01/classes.myair"

# WHAT DEFINITION: with it instead of the one in the sources, parts.scm says WHAT
pids=()
noticed() {
	local other=$dir/other${#pids[@]}
	echo "$2" >"$other.myair"
	{
		"$lisp" -I elab -I . $src/parts.scm "$other.myair" $src/{arena,main}.myair "${sources[@]}" >"$other" 2>&1 || true
		grep -qF -- "$1" "$other" || fail "not noticed, $1: $2"
	} &
	pids+=($!)
	((${#pids[@]} % 4)) || wait -n || exit 1
}
end='(jump next (A))'
jump='(push-list op-jump 1 2 1 2 0 0 0 0)' block='(push-list op-block 1 2 64 64 0 0 0 0)'
# 8 branches count, whether they are closed or not
noticed '(define branch-share 2048)' "(lowering row-empty 1 (A) (begin) ($(printf "(push-branch 0) $jump %.0s" {1..8})) $end)"
# 5 branches stay open, as a block follows each arm
noticed '(define branch-slack 800)' "(lowering row-empty 1 (A) (begin) ($(printf "(push-branch 0) $jump $block %.0s" {1..5})) $end)"
noticed 'more than 2 blocks' "(lowering row-word 2 (A) (begin (a-split l) (a-split k) (a-split m)) ((num 3 0)) $end)"
noticed 'more than 2 blocks' "(lowering row-body 2 (A) (begin (a-split l) (a-split k)) ((open-code (item b))) $end)"
noticed 'the stack is too small' '(define stack-size (* 40 (size work)))'
noticed 'v is a length' "(lowering row-new 1 (A) (begin) ((push-made 1 0)) $end)"
noticed 'too many words in front' "(lowering row-jump 1 (A) (begin) ((push-list op-jump 1 4 1 2 0 0 0 0)) $end)"
noticed 'this is not counted' "(block sink-forget (A) (state! pos (+ (state pos) 100)) $end)"
noticed 'the bound is for 1 loop' "(block sink-forget (A) (loop loads ((i 0)) (emit 0 8)) $end)"
# a constant that sets 16 names more
sets='(get-slot 4 2 (item c) 3)'
noticed '(define change-share-large 16384)' "(define stack-size (* 400 (size work)))
	(macro (new-constant r b l) (items (new-object r b 3 4 l 2 1) (open-block l (field A arena types) 2) $(printf "$sets %.0s" {1..16})))"
for pid in "${pids[@]}"; do wait "$pid" || exit 1; done

# 700,000 records and words always have to fit into the 2^31 octets of an ELF, behind at most 2^20 of the header and the like; in each a
# comparison that waits takes up to 38 octets more
"$lisp" -I elab -I . $src/parts.scm --rows $src/{arena,main}.myair "${sources[@]}" >"$dir/rows"
most=$(tr -d '()' <"$dir/rows" | awk '$1 == 0 && NR > 1 { exit } { print $3; print $9 }' | sort -n | tail -1)
((700000 * (most + 38) + (1 << 20) <= 1 << 31)) || fail "an item takes up to $most octets of ELF"

# NAME FILE ...: the program of the files
build() {
	"$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$dir/$1.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/$1.yair" "$dir/$1"
	chmod +x "$dir/$1"
}
build usage $src/{parts,arena,start,alone}.myair $src/tests/usage.myair "${sources[@]}"
build shape $src/tests/shape.myair

count=0
# TO ...: all shapes, or those of the name `only`, with the outputs TO that their rank can have
run() {
	local name rank to octets out out_part log log_part open open_part got
	while read -r name rank _; do
		[[ -z ${only:-} || $name == "$only" ]] || continue
		"$dir/shape" <"$dir/shapes/$name" >"$dir/in"
		octets=$(stat -c %s "$dir/in")
		for to; do
			((to == 3 || to <= rank + 1)) || continue
			printf '%b' "\\x0$to" | dd of="$dir/in" bs=1 seek=24 conv=notrunc status=none
			got=0
			"$dir/usage" <"$dir/in" >"$dir/used" || got=$?
			# calls of Linux and more than 1000 parameters, which no module can have
			if ((to == 3)) && [[ $name =~ (^|-)ask$|000$ ]]; then
				((got == 23 || got == 24)) || fail "$name with the output $to: exit $got, not refused"
				continue
			fi
			((got == 0)) || fail "$name with the output $to: exit $got"
			read -r out out_part log log_part open open_part < <(od -An -v -tu8 -w48 "$dir/used")
			[[ -z $all ]] || echo "$name $to $octets $((out * 64 / octets)) $((out_part * 64 / octets)) $((log * 64 / octets)) $((log_part * 64 / octets)) $((open * 64 / octets)) $((open_part * 64 / octets))"
			((out <= out_part && log <= log_part && open <= open_part)) || fail "$name with the output $to takes more than its part"
			count=$((count + 1))
		done
	done <"$dir/shapes/shapes"
}
mkdir "$dir/shapes"
"$lisp" -I . $src/tests/shapes.scm "$dir/shapes" "$records"
run 0
# 320 MB of records, more than an ELF may have
((records < 1000000)) || only=get run 1
((records <= 30000)) || "$lisp" -I . $src/tests/shapes.scm "$dir/shapes" 30000
run 1 2 3
echo "parts: $count runs with shapes of $records records in their parts: OK"
