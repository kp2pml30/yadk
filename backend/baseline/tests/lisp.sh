#!/usr/bin/env bash
# Programs of the Lisp's dialect through the baseline compiler: as records of the ranks 1 and 0 against lower.scm of the Lisp and the lowering of
# objects, and as ELFs, which are the same from the dialect and from both kinds of records. The first ones run
# Usage: lisp.sh YA-ELAB COMPILER DIR COUNT SEED
set -euo pipefail
lisp=$1 compiler=$2 dir=$3 count=$4 seed=$5
cd "$(dirname "$0")/../../.."
ulimit -c 0
fail() { echo "baseline, Lisp: $*" >&2; exit 1; }
source elab/limited.sh
# TO IN OUT: the compiler with the output TO in the header, which is its 4th word
compile() {
	local got=0
	{ head -c 24 "$2"; printf '%b' "\\x0$1"; tail -c +26 "$2"; } | "$compiler" >"$3" 2>"$dir/err" || got=$?
	return "$got"
}
"$lisp" -I elab -I . backend/baseline/tests/lisp.scm make "$dir" "$count" "$seed"
taken=() refused=0
for f in "$dir"/*.lisp; do
	n=${f%.lisp}
	if [[ -e $n.want1 ]]; then
		compile 2 "$f" "$n.out1" || fail "$(basename "$n"): no records of rank 1: $(<"$dir/err")"
		compile 1 "$f" "$n.out0" || fail "$(basename "$n"): no records of rank 0: $(<"$dir/err")"
		compile 0 "$f" "$n.elf" || fail "$(basename "$n"): no ELF: $(<"$dir/err")"
		for r in 1 0; do
			compile 0 "$n.out$r" "$dir/again" || fail "$(basename "$n"): no ELF from rank $r: $(<"$dir/err")"
			cmp "$n.elf" "$dir/again" || fail "$(basename "$n"): another ELF from rank $r"
		done
		taken+=("$(basename "$n")")
	else
		for to in 0 1 2; do
			got=0
			compile "$to" "$f" "$dir/out" || got=$?
			((got == 1)) || fail "$(basename "$n"): exit $got, not refused"
		done
		refused=$((refused + 1))
	fi
done
for n in "$dir"/{,heap-}{binds,long-bind}; do
	for to in 0 1 2; do compile "$to" "$n.bind" "$n.to$to" || fail "$(basename "$n"): no output $to: $(<"$dir/err")"; done
	for to in 1 2; do
		compile 0 "$n.to$to" "$dir/again" && cmp "$n.to0" "$dir/again" || fail "$(basename "$n"): another ELF from its output $to"
	done
	chmod +x "$n.to0"
done
for n in binds heap-binds; do [[ $(limited "$dir/$n.to0") == bound ]] || fail "$n: other output"; done
for n in {,heap-}too-long-bind-{0,1,2}; do
	got=0
	compile "${n##*-}" "$dir/${n%-*}.bind" "$dir/out" || got=$?
	((got == 1)) || fail "$n: exit $got, not refused"
done
for f in "$dir"/*.broken; do
	for to in 0 1 2; do
		got=0
		compile "$to" "$f" "$dir/out" || got=$?
		((got <= 1)) || fail "exit $got for $(basename "$f")"
	done
done
# a program of each rank that stops at the end of each record but the last one, and 1 octet earlier
for f in "$dir"/{e0.lisp,nested.lisp,nested.out0}; do
	mapfile -t words < <(od -An -v -tu8 -w8 "$f")
	at=8
	while ((at < ${#words[@]})); do
		for size in $((at * 8)) $((at * 8 - 1)); do
			got=0
			head -c "$size" "$f" | "$compiler" >"$dir/out" 2>"$dir/err" || got=$?
			((got == 1)) || fail "exit $got for the first $size octets of $(basename "$f")"
		done
		at=$((at + 8 + words[at + 2]))
	done
	((at == ${#words[@]})) || fail "no records: $(basename "$f")"
done
"$lisp" -I elab -I . backend/baseline/tests/lisp.scm compare "$dir" "${taken[@]}"

chmod +x "$dir"/e*.elf
seq 40000 >"$dir/in"
# N STATUS: elf N of `elves` in frontend/lisp/tests/programs.scm ends with STATUS, and leaves its output in $dir/out and $dir/err
ends() {
	local got=0
	limited "$dir/e$1.elf" <"$dir/in" >"$dir/out" 2>"$dir/err" || got=$?
	[[ $got == "$2" ]] || fail "ELF $1: exit $got, not $2"
}
as() { head -c "$1" /dev/zero | tr '\0' A; }
ends 0 0 && cmp "$dir/in" "$dir/out"
ends 1 1 && [[ $(<"$dir/out") == A && $(<"$dir/err") == "error: no such thing" ]] || fail "ELF 1: other output"
ends 2 0 && [[ $(<"$dir/out") == "(000300000000000000" ]] || fail "ELF 2: other output"
ends 3 0 && [[ $(<"$dir/out") == -E47483648 ]] || fail "ELF 3: other output"
n=4
for size in 65536 65537 200000; do
	ends "$n" 0 && as "$size" | cmp - "$dir/out"
	n=$((n + 1))
done
echo "baseline: ${#taken[@]} programs of the Lisp, $refused more to refuse, and $n ELFs run: OK"
