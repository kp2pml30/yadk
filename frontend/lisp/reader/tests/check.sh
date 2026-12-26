#!/usr/bin/env bash
# The reader: the programs of ../../tests/programs.scm do the same as by the pass in SX, it takes the texts that the pass takes, but for its limits, and
# a text needs no more of the arena than is there. The parts run side by side
# Usage: check.sh [YA-ELAB [COUNT [SEED]]]
set -euo pipefail
lisp=${1:-ya-elab} count=${2:-60} seed=${3:-1}
# how many of the texts by hand are taken, and how many aren't
expected="40 140"
cd "$(dirname "$0")/../../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "reader: $*" >&2; exit 1; }
ulimit -c 0
source elab/limited.sh
src=frontend/lisp/reader baseline=backend/baseline
loops=($src/{text,records,forms}.myair)
texts() { "$lisp" -I elab -I . $src/tests/texts.scm "$@"; }

"$lisp" -I elab -I . $src/parts.scm $src/arena.myair "${loops[@]}" >"$dir/parts.myair"
cmp "$dir/parts.myair" $src/parts.myair || fail "write parts.myair again: parts.scm $src/{arena,text,records,forms}.myair"
echo '(block one-more (R) (waits do-end 0 0 0 0 0 0) (done))' >"$dir/more.myair"
! "$lisp" -I elab -I . $src/parts.scm $src/arena.myair "${loops[@]}" "$dir/more.myair" >"$dir/out" 2>&1 || fail "an item that is not counted"

# PID ...: all of them end well
all_of() {
	local pid bad=0
	for pid; do wait "$pid" || bad=1; done
	((bad == 0)) || exit 1
}
# NAME FILE ...: the program of the files
build() {
	"$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$dir/$1.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/$1.yair" "$dir/$1"
	chmod +x "$dir/$1"
}
build reader $baseline/start.myair $src/{parts,arena,main,write}.myair "${loops[@]}" &
pids=($!)
build both $baseline/{parts,arena,start}.myair $src/compile.myair $baseline/{main,loop,amd64,objects,lisp}.myair $src/{parts,arena,main}.myair "${loops[@]}" &
pids+=($!)
build baseline $baseline/{parts,arena,start,alone,main,loop,amd64,objects,lisp}.myair &
pids+=($!)
build usage $baseline/start.myair $src/{parts,arena,main}.myair $src/tests/usage.myair "${loops[@]}" &
pids+=($!)
# 1 part of each is too small
shares=(node step symbol undone todo const result)
for part in "${shares[@]}"; do
	sed -E "s/^(\(define $part-share) .*/\1 1)/" $src/parts.myair >"$dir/tight-$part.myair"
	build "tight-$part" $baseline/start.myair "$dir/tight-$part.myair" $src/{arena,main,write}.myair "${loops[@]}" &
	pids+=($!)
done
all_of "${pids[@]}"
"$lisp" -I elab -I . $src/runtime.scm "$dir/runtime"
runtime=$(od -An -v -tu8 -j32 -N8 "$dir/runtime")

# Each part has its own directory W

# NAME TEXT: the program NAME with the text, its output in $w/out, and its status in `got`
run() {
	got=0
	cat "$dir/runtime" "$2" | limited "$dir/$1" >"$w/out" 2>"$w/err" || got=$?
}
# RECORDS NAME: $w/elf is what the baseline makes of them: 5 s for the most records
compile() { limited_to 1G 60 "$dir/baseline" <"$1" >"$w/elf" || fail "$2: exit $? of the baseline"; }
# TEXT: refused, with a place in it and a reason
refused() {
	run reader "$1"
	[[ $got == 1 && ! -s $w/out && $(<"$w/err") =~ ^[0-9a-f]{14}2[0-9]$ ]] || fail "$(basename "$1"): exit $got, not refused: $(<"$w/err")"
	((16#$(head -c 14 "$w/err") <= $(stat -c %s "$1"))) || fail "$(basename "$1"): a place behind the text"
}
# TEXT: with a part too small the same as in $w/want or refused, each part in turn
turn=0
tight() {
	local part=${shares[turn++ % ${#shares[@]}]}
	run "tight-$part" "$1"
	if ((got == 0)); then
		cmp "$w/out" "$w/want" || fail "$(basename "$1"): other records with few $part"
		echo same >>"$w/tight"
	else
		((got == 1)) && [[ $(<"$w/err") == *29 ]] || fail "$(basename "$1"): exit $got with few $part: $(<"$w/err")"
		echo "$part" >>"$w/tight"
	fi
}

# FILE RECORDS: how the program ends
ends() {
	compile "$2" "$(basename "$1")"
	chmod +x "$w/elf"
	local status=0
	limited "$w/elf" <"$dir/in" >"$w/$1.out" 2>"$w/$1.err" || status=$?
	echo "$status" >"$w/$1.status"
}
# NAME: whether the program had no memory or no time, so there is nothing to compare
cut_off() { [[ $(<"$w/$1.status") == 137 || $(<"$w/$1.status") == 124 ]]; }
# FROM STEP: every STEP-th program
programs() {
	local i n kind what
	for ((i = $1; i < programs; i += $2)); do
		n=$dir/programs/$i
		ends today "$n.today"
		! cut_off today || fail "$i: should end, but has no memory (137) or no time (124) by the pass in SX: $(<"$w/today.status")"
		for kind in core let; do
			run reader "$n.$kind"
			((got == 0)) || fail "$i.$kind: exit $got: $(<"$w/err")"
			mv "$w/out" "$w/want"
			ends new "$w/want"
			! cut_off new || fail "$i.$kind: no memory or no time ($(<"$w/new.status")), but today's ends: $(head -c 2000 "$n.$kind")"
			for what in status out err; do cmp "$w/today.$what" "$w/new.$what" || fail "$i.$kind: another $what"; done
			run both "$n.$kind"
			((got == 0)) && cmp "$w/out" "$w/elf" || fail "$i.$kind: another ELF from 1 program"
			tight "$n.$kind"
		done
	done
}

# FROM STEP: every STEP-th text
taken() {
	local files=("$dir"/taken/*) i f
	for ((i = $1; i < ${#files[@]}; i += $2)); do
		f=${files[i]}
		if [[ $f == *.no ]]; then
			refused "$f"
			continue
		fi
		run reader "$f"
		((got == 0)) || fail "$(basename "$f"): refused: $(<"$w/err")"
		mv "$w/out" "$w/want"
		compile "$w/want" "$(basename "$f")"
		tight "$f"
	done
}

# what is allowed at most, and 1 more. Behind the text are 2 more instructions
limits() {
	local f most
	mkdir "$w/texts"
	texts limits "$w/texts"
	lambdas() { awk -v n="$1" 'BEGIN { for (i = 0; i < n; i++) printf "(define f%d(#lambda()car))", i; print "(define main car)" }'; }
	ones() { awk -v n="$1" 'BEGIN { printf "(define main (#quote ("; for (i = 0; i < n; i++) printf "1 "; print ")))" }'; }
	# the runtime's blocks, the start and that of the program
	most=$((250000 - $(od -An -v -tu8 -j8 -N8 "$dir/runtime") - 2))
	lambdas "$most" >"$w/texts/blocks.yes"
	lambdas $((most + 1)) >"$w/texts/blocks.no"
	# 2 for each number; 10 constants, 5 ops of the program with 3 words in lists, 2 at the end
	most=$(((2000000 - runtime / 8 - 20) / 2))
	ones "$most" >"$w/texts/instructions.yes"
	ones $((most + 1)) >"$w/texts/instructions.no"
	for f in "$w"/texts/*.yes; do
		run reader "$f"
		((got == 0)) || fail "$(basename "$f"): exit $got: $(<"$w/err")"
		mv "$w/out" "$w/want"
		compile "$w/want" "$(basename "$f")"
		refused "${f%.yes}.no"
		[[ $(<"$w/err") == *28 ]] || fail "$(basename "$f"): no limit but $(<"$w/err")"
	done
	# octets, a program with blanks behind it, without a file of this size
	blanks() { cat "$dir/runtime"; printf '(define main car)'; head -c $(($1 - 17)) /dev/zero | tr '\0' ' '; }
	most=$((2 ** 27 - 1))
	local got=0
	blanks "$most" | limited "$dir/reader" >"$w/out" 2>"$w/err" || got=$?
	((got == 0)) || fail "$most octets: exit $got: $(<"$w/err")"
	compile "$w/out" "$most octets"
	got=0
	blanks $((most + 1)) | limited "$dir/reader" >"$w/out" 2>"$w/err" || got=$?
	[[ $got == 1 && ! -s $w/out && $(<"$w/err") == 0000000000000028 ]] || fail "$((most + 1)) octets: exit $got, no limit: $(<"$w/err")"
}

# HEAD WHAT: refused, as there is no runtime
no_runtime() {
	local got=0
	limited "$dir/reader" <"$1" >"$w/out" 2>"$w/err" || got=$?
	[[ $got == 1 && ! -s $w/out && $(<"$w/err") == *20 ]] || fail "exit $got for $2"
	echo "$2" >>"$w/heads"
}
# no runtime: nothing, a part of it, another version, rank or length
heads() {
	local size at
	for size in 0 8 63 64 1000 $((runtime + 63)); do
		head -c "$size" "$dir/runtime" >"$w/head"
		no_runtime "$w/head" "$size octets of the runtime"
	done
	for at in 0 15 16 32 38 39; do
		cp "$dir/runtime" "$w/head"
		printf '\x81' | dd of="$w/head" bs=1 seek="$at" conv=notrunc status=none
		no_runtime "$w/head" "a wrong octet $at of the head"
	done
}

# SIZE: the worst texts of about SIZE octets
shapes() {
	local size=$1 f parts i
	mkdir "$w/texts"
	texts shapes "$w/texts" "$size"
	for f in "$w"/texts/*; do
		run usage "$f"
		if ((got != 0)); then
			# more instructions than there may be
			((size > 2000)) && [[ $(<"$w/err") == *28 ]] || fail "$(basename "$f") of $size octets: exit $got: $(<"$w/err")"
			continue
		fi
		read -ra parts < <(od -An -v -tu8 -w112 "$w/out")
		[[ -z ${SHAPES:-} ]] || echo "$(basename "$f") $(stat -c %s "$f") ${parts[*]}"
		for i in 0 2 4 6 8 10 12; do ((parts[i] <= parts[i + 1])) || fail "$(basename "$f") of $size octets takes more than part $i"; done
		echo "$f" >>"$w/shapes"
		((size == 2000)) || continue
		run reader "$f"
		mv "$w/out" "$w/want"
		for i in "${shares[@]}"; do tight "$f"; done
	done
}

mkdir "$dir/programs" "$dir/taken"
seq 5000 >"$dir/in"
texts programs "$dir/programs" "$count" "$seed" >"$dir/programs.count" &
pids=($!)
texts taken "$dir/taken" "$((count * 50))" "$seed" >"$dir/taken.count" &
pids+=($!)
all_of "${pids[@]}"
programs=$(<"$dir/programs.count")
read -r all by_hand <"$dir/taken.count"
files=("$dir"/taken/*)
((${#files[@]} == all)) || fail "${#files[@]} of $all texts are there"
# a text by hand that changes sides is seen here
[[ $by_hand == "$expected" ]] || fail "$by_hand texts by hand are taken and refused, not $expected"

pids=()
# COMMAND ...: as a part of its own
part() {
	local w=$dir/part${#pids[@]}
	mkdir "$w"
	"$@" &
	pids+=($!)
}
for i in 0 1 2; do part programs $i 3; done
for i in 0 1 2 3; do part taken $i 4; done
part limits
part heads
for size in 1 2000 25000 100000; do part shapes $size; done
all_of "${pids[@]}"

cat "$dir"/part*/tight >"$dir/tight"
for part in "${shares[@]}" same; do grep -qx "$part" "$dir/tight" || fail "no text that shows a tight arena: $part"; done
yes=("$dir"/taken/*.yes)
echo "reader: $programs programs do the same by 2 ways each, $(grep -cvx same "$dir/tight") of $(wc -l <"$dir/tight") times a tight arena is full;" \
	"${#yes[@]} of $all texts taken, $((all - ${#yes[@]})) refused, by hand ${expected/ / and }; $(cat "$dir"/part*/heads | wc -l) heads and $(cat "$dir"/part*/shapes | wc -l) shapes: OK"
