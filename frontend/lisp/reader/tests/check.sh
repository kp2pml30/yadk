#!/usr/bin/env bash
# The reader: the programs of ../../tests/programs.scm do the same as by the pass in SX, it takes the texts that the pass takes, but for its limits, and
# a text needs no more of the arena than is there
# Usage: check.sh [YA-ELAB [COUNT [SEED]]]
set -euo pipefail
lisp=${1:-ya-elab} count=${2:-60} seed=${3:-1}
cd "$(dirname "$0")/../../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "reader: $*" >&2; exit 1; }
ulimit -c 0
source frontend/lisp/tests/limited.sh
src=frontend/lisp/reader baseline=backend/baseline
loops=($src/{text,records,forms}.myair)
texts() { "$lisp" -I elab -I . $src/tests/texts.scm "$@"; }

"$lisp" -I elab -I . $src/parts.scm $src/arena.myair "${loops[@]}" >"$dir/parts.myair"
cmp "$dir/parts.myair" $src/parts.myair || fail "write parts.myair again: parts.scm $src/{arena,text,records,forms}.myair"
echo '(block one-more (R) (waits do-end 0 0 0 0 0 0) (done))' >"$dir/more.myair"
! "$lisp" -I elab -I . $src/parts.scm $src/arena.myair "${loops[@]}" "$dir/more.myair" >"$dir/out" 2>&1 || fail "an item that is not counted"

# NAME FILE ...: the program of the files
build() {
	"$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$dir/$1.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/$1.yair" "$dir/$1"
	chmod +x "$dir/$1"
}
build reader $src/{parts,arena,main,write}.myair "${loops[@]}"
build both $baseline/{parts,arena}.myair $src/{parts,arena,main,compile}.myair "${loops[@]}" $baseline/{main,loop,amd64,objects,lisp}.myair
build baseline $baseline/{parts,arena,main,loop,amd64,objects,lisp}.myair
build usage $src/{parts,arena,main}.myair $src/tests/usage.myair "${loops[@]}"
# 1 part of each is too small
shares=(node step symbol undone todo const result)
for part in "${shares[@]}"; do
	sed -E "s/^(\(define $part-share) .*/\1 1)/" $src/parts.myair >"$dir/tight.myair"
	build "tight-$part" "$dir/tight.myair" $src/{arena,main,write}.myair "${loops[@]}"
done
"$lisp" -I elab -I . $src/runtime.scm "$dir/runtime"

# NAME TEXT: the program NAME with the text, its output in $dir/out, and its status in `got`
run() {
	got=0
	cat "$dir/runtime" "$2" | "$dir/$1" >"$dir/out" 2>"$dir/err" || got=$?
}
# TEXT: refused, with a place in it and a reason
refused() {
	run reader "$1"
	[[ $got == 1 && ! -s $dir/out && $(<"$dir/err") =~ ^[0-9a-f]{14}2[0-9]$ ]] || fail "$(basename "$1"): exit $got, not refused: $(<"$dir/err")"
	((16#$(head -c 14 "$dir/err") <= $(stat -c %s "$1"))) || fail "$(basename "$1"): a place behind the text"
}
# TEXT: with a part too small the same as in $dir/want or refused, each part in turn
tight() {
	local part=${shares[turn++ % ${#shares[@]}]}
	run "tight-$part" "$1"
	if ((got == 0)); then
		cmp "$dir/out" "$dir/want" || fail "$(basename "$1"): other records with few $part"
		same=$((same + 1))
	else
		((got == 1)) && [[ $(<"$dir/err") == *29 ]] || fail "$(basename "$1"): exit $got with few $part: $(<"$dir/err")"
		full[$part]=$((${full[$part]:-0} + 1))
	fi
}

declare -A full
turn=0 same=0
mkdir "$dir/programs"
programs=$(texts programs "$dir/programs" "$count" "$seed")
seq 5000 >"$dir/in"
# FILE RECORDS: how the program ends
ends() {
	"$dir/baseline" <"$2" >"$dir/elf" || fail "$(basename "$1"): refused by the baseline"
	chmod +x "$dir/elf"
	local status=0
	limited "$dir/elf" <"$dir/in" >"$dir/$1.out" 2>"$dir/$1.err" || status=$?
	echo "$status" >"$dir/$1.status"
}
# NAME: whether the program had no memory or no time, so there is nothing to compare
cut_off() { [[ $(<"$dir/$1.status") == 137 || $(<"$dir/$1.status") == 124 ]]; }
endless=()
for ((i = 0; i < programs; i++)); do
	n=$dir/programs/$i
	ends today "$n.today"
	if cut_off today; then
		endless+=("$i: $(<"$dir/today.status")")
		continue
	fi
	for kind in core let; do
		run reader "$n.$kind"
		((got == 0)) || fail "$i.$kind: exit $got: $(<"$dir/err")"
		mv "$dir/out" "$dir/records"
		ends new "$dir/records"
		! cut_off new || fail "$i.$kind: no memory or no time ($(<"$dir/new.status")), but today's ends: $(head -c 2000 "$n.$kind")"
		for what in status out err; do cmp "$dir/today.$what" "$dir/new.$what" || fail "$i.$kind: another $what"; done
		run both "$n.$kind"
		((got == 0)) && cmp "$dir/out" "$dir/elf" || fail "$i.$kind: another ELF from 1 program"
		mv "$dir/records" "$dir/want"
		tight "$n.$kind"
	done
done
((${#endless[@]} == 0)) || fail "programs that should end have no memory (137) or no time (124) by the pass in SX: ${endless[*]}"

mkdir "$dir/taken"
all=$(texts taken "$dir/taken" "$((count * 50))" "$seed")
yes=0
for f in "$dir"/taken/*.yes; do
	run reader "$f"
	((got == 0)) || fail "$(basename "$f"): refused: $(<"$dir/err")"
	"$dir/baseline" <"$dir/out" >"$dir/elf" || fail "$(basename "$f"): refused by the baseline"
	mv "$dir/out" "$dir/want"
	tight "$f"
	yes=$((yes + 1))
done
for f in "$dir"/taken/*.no; do refused "$f"; done

# what is allowed at most, and 1 more. Behind the text are 2 more instructions
mkdir "$dir/limits"
texts limits "$dir/limits"
runtime=$(od -An -v -tu8 -j32 -N8 "$dir/runtime")
lambdas() { awk -v n="$1" 'BEGIN { for (i = 0; i < n; i++) printf "(define f%d(#lambda()car))", i; print "(define main car)" }'; }
ones() { awk -v n="$1" 'BEGIN { printf "(define main (#quote ("; for (i = 0; i < n; i++) printf "1 "; print ")))" }'; }
# the runtime's blocks, the start and that of the program
most=$((250000 - $(od -An -v -tu8 -j8 -N8 "$dir/runtime") - 2))
lambdas "$most" >"$dir/limits/blocks.yes"
lambdas $((most + 1)) >"$dir/limits/blocks.no"
# 2 for each number; 8 constants, 5 ops of the program with 3 words in lists, 2 at the end
most=$(((2000000 - runtime / 8 - 18) / 2))
ones "$most" >"$dir/limits/instructions.yes"
ones $((most + 1)) >"$dir/limits/instructions.no"
for f in "$dir"/limits/*.yes; do
	run reader "$f"
	((got == 0)) || fail "$(basename "$f"): exit $got: $(<"$dir/err")"
	"$dir/baseline" <"$dir/out" >"$dir/elf" || fail "$(basename "$f"): refused by the baseline"
	refused "${f%.yes}.no"
	[[ $(<"$dir/err") == *28 ]] || fail "$(basename "$f"): no limit but $(<"$dir/err")"
done

# no runtime: nothing, a part of it, another version, rank or length
bad=0
for size in 0 8 63 64 1000 $((runtime + 63)); do
	head -c "$size" "$dir/runtime" >"$dir/head"
	got=0
	"$dir/reader" <"$dir/head" >"$dir/out" 2>"$dir/err" || got=$?
	[[ $got == 1 && ! -s $dir/out && $(<"$dir/err") == *20 ]] || fail "exit $got for $size octets of the runtime"
	bad=$((bad + 1))
done
for at in 0 15 16 32 38 39; do
	cp "$dir/runtime" "$dir/head"
	printf '\x81' | dd of="$dir/head" bs=1 seek="$at" conv=notrunc status=none
	got=0
	"$dir/reader" <"$dir/head" >"$dir/out" 2>"$dir/err" || got=$?
	[[ $got == 1 && ! -s $dir/out && $(<"$dir/err") == *20 ]] || fail "exit $got for a wrong octet $at of the head"
	bad=$((bad + 1))
done

shapes=0
for size in 1 2000 25000 100000; do
	mkdir "$dir/shapes$size"
	texts shapes "$dir/shapes$size" "$size"
	for f in "$dir/shapes$size"/*; do
		run usage "$f"
		if ((got != 0)); then
			# more instructions than there may be
			((size > 2000)) && [[ $(<"$dir/err") == *28 ]] || fail "$(basename "$f") of $size octets: exit $got: $(<"$dir/err")"
			continue
		fi
		read -ra parts < <(od -An -v -tu8 -w112 "$dir/out")
		[[ -z ${SHAPES:-} ]] || echo "$(basename "$f") $(stat -c %s "$f") ${parts[*]}"
		for i in 0 2 4 6 8 10 12; do ((parts[i] <= parts[i + 1])) || fail "$(basename "$f") of $size octets takes more than part $i"; done
		shapes=$((shapes + 1))
		((size == 2000)) || continue
		run reader "$f"
		mv "$dir/out" "$dir/want"
		for _ in "${shares[@]}"; do tight "$f"; done
	done
done
for part in "${shares[@]}"; do ((${full[$part]:-0} > 0)) || fail "no text needs more of $part than its slack"; done
((same > 0)) || fail "no text fits into a tight arena"
echo "reader: $programs programs do the same by 2 ways each, $((turn - same)) of $turn times a tight arena is full; $yes of $all texts taken; $bad heads and $shapes shapes: OK"
