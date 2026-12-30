#!/usr/bin/env bash
# The modules of the baseline compiler: for the programs that check.sh and lisp.sh have made it refuses what it refuses as an ELF, and else
# writes a module; those of wasm.scm and programs of the Lisp do in wasmtime what their ELFs do, with files too
# Usage: wasm.sh YA-ELAB COMPILER TIGHT DIR COUNT SEED, where TIGHT is a compiler with too small an arena, DIR/cases has the programs of bottom.scm
# and DIR/lisp those of lisp.scm. WASMTIME is the wasmtime
set -euo pipefail
lisp=$1 compiler=$2 tight=$3 dir=$4 count=$5 seed=$6
wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../.."
ulimit -c 0
fail() { echo "baseline, WASM: $*" >&2; exit 1; }
source elab/limited.sh
"$wasmtime" --version >/dev/null || fail "no wasmtime"
mkdir "$dir/wasm"
# TO IN OUT [COMPILER]: the output TO; the status is that of the compiler
compile() {
	local got=0
	{ head -c 24 "$2"; printf '%b' "\\x0$1"; tail -c +26 "$2"; } | "${4:-$compiler}" >"$3" 2>"$dir/err" || got=$?
	((got <= 1)) || fail "exit $got with the output $1 for $(basename "$2")"
	return "$got"
}

taken=0 refused=0 other=0 full=0
for f in "$dir"/cases/*.in "$dir"/lisp/*.lisp "$dir"/lisp/*.bind; do
	name=$(basename "$f")
	want=0 got=0
	compile 0 "$f" "$dir/out" || want=$?
	why=$(<"$dir/err")
	compile 3 "$f" "$dir/wasm/$name.wasm" || got=$?
	if ((got == 0)); then
		((want == 0)) || fail "$name is taken, but not as an ELF: $why"
		taken=$((taken + 1))
	elif ((want == 0)); then
		# a call that the host has not, or too many arguments
		[[ $(<"$dir/err") == *0[78] ]] || fail "$name is refused: $(<"$dir/err")"
		other=$((other + 1))
	else
		[[ $(<"$dir/err") == "$why" || $(<"$dir/err") == *0[78] ]] || fail "$name is refused for another reason than as an ELF: $(<"$dir/err"), not $why"
		refused=$((refused + 1))
	fi
	small=0
	compile 3 "$f" "$dir/out" "$tight" || small=$?
	if ((small == 0)); then cmp "$dir/out" "$dir/wasm/$name.wasm" || fail "other octets in the tight arena for $name"; fi
	((small == got)) || full=$((full + 1))
	((got == 0)) || : >"$dir/wasm/$name.wasm"
done
((full > 0)) || fail "no arena is full"
find "$dir/wasm" -name '*.wasm' -size +0 -print0 | xargs -0 -r -n 50 "$lisp" -I . backend/baseline/tests/without-data.scm
find "$dir/wasm" -name '*.wasm' -size +0 -print0 | xargs -0 -r -n 50 "$lisp" -I elab/tests -I elab -I . backend/wasm/tests/decode.scm
for f in "$dir"/{cases,lisp}/*.broken; do compile 3 "$f" "$dir/out" || true; done

mkdir "$dir/run"
"$lisp" -I . backend/baseline/tests/wasm.scm "$dir/run" "$count" "$seed"
seq 40000 >"$dir/run/in"
runs=0
for f in "$dir"/run/*.run; do
	n=${f%.run} name=$(basename "$f" .run)
	compile 0 "$f" "$n.elf" || fail "$name: no ELF: $(<"$dir/err")"
	compile 3 "$f" "$n.wasm" || fail "$name: no module: $(<"$dir/err")"
	chmod +x "$n.elf"
	want=0 got=0
	limited "$n.elf" <"$dir/run/in" >"$dir/want" || want=$?
	limited_to 1G 60 "$wasmtime" "$n.wasm" <"$dir/run/in" >"$dir/out" 2>"$dir/err" || got=$?
	((got == want)) || fail "$name: exit $got, not $want: $(head -c 300 "$dir/err")"
	cmp "$dir/out" "$dir/want" || fail "$name: other output"
	runs=$((runs + 1))
done
for f in "$dir"/run/*.refused; do
	compile 3 "$f" "$dir/out" && fail "$(basename "$f") isn't refused"
	[[ $(<"$dir/err") == *0[78] ]] || fail "$(basename "$f") is refused: $(<"$dir/err")"
done
# 1 block with 2^19 and with 2^21 sums, of 7 octets each: engines take 7,654,321 in a function
words() { local w; for w; do printf '%b' "\\x$(printf %x "$w")\\x0\\x0\\x0\\x0\\x0\\x0\\x0"; done; }
words 3 64 0 2 1 1 0 0 >"$dir/sums"
for k in 19 21; do
	for ((i = $([[ $k == 19 ]] && echo 0 || echo 19); i < k; i++)); do cat "$dir/sums" "$dir/sums" >"$dir/twice"; mv "$dir/twice" "$dir/sums"; done
	{ words 1 1 0 3 0 0 0 0  0 0 0 0 0 0 0 0  1 64 0 1 0 0 0 1; cat "$dir/sums"; words 22 0 0 0 1 0 0 0; } >"$dir/long$k"
done
compile 3 "$dir/long19" "$dir/out" || fail "2^19 sums are refused: $(<"$dir/err")"
compile 3 "$dir/long21" "$dir/out" && fail "2^21 sums aren't refused"
[[ $(<"$dir/err") == *09 ]] || fail "2^21 sums are refused: $(<"$dir/err")"
rm "$dir/sums" "$dir"/long*
compile 3 "$dir/run/hang.wait" "$dir/run/hang.wasm" || fail "hang: no module: $(<"$dir/err")"
got=0
limited_to 1G 2 "$wasmtime" "$dir/run/hang.wasm" || got=$?
((got == 124)) || fail "hang: exit $got"

programs=frontend/lisp/tests/programs
for f in backend/baseline/hello.scm backend/baseline/tests/arithmetic.scm $programs/{eqv,symbols,strings}.scm; do
	name=$(basename "$f" .scm)
	for target in '' --wasm; do
		YA_ELAB=$lisp BASELINE=$compiler backend/baseline/lisp.sh $target "$f" "$dir/run/$name$target" 2>"$dir/err" || fail "$name: lisp.sh $target ends with $?: $(<"$dir/err")"
	done
	# without a collector `strings` takes 1.4 GB
	limited_to 3G 60 "$dir/run/$name" >"$dir/want" || fail "$name: the ELF ends with $?"
	limited_to 3G 60 "$wasmtime" "$dir/run/$name--wasm" >"$dir/out" 2>"$dir/err" || fail "$name: exit $?: $(head -c 300 "$dir/err")"
	[[ -s $dir/out ]] && cmp "$dir/out" "$dir/want" || fail "$name: other output"
	runs=$((runs + 1))
done

# files: as on Linux, where the paths start at the current directory
YA_ELAB=$lisp BASELINE=$compiler backend/baseline/lisp.sh --wasm $programs/files.scm "$dir/run/files.wasm" 2>"$dir/err" || fail "files: $(<"$dir/err")"
YA_ELAB=$lisp BASELINE=$compiler backend/baseline/lisp.sh --wasm backend/baseline/tests/paths.scm "$dir/run/paths.wasm" 2>"$dir/err" || fail "paths: $(<"$dir/err")"
mkdir -p "$dir"/run/files "$dir"/run/{root/onefold,root/one,one/twofold,two}
: >"$dir/run/files/closed"
chmod 0 "$dir/run/files/closed"
(cd "$dir/run/files" && printf 'from stdin' | limited_to 1G 60 "$wasmtime" --dir=. --dir=/dev ../files.wasm) >"$dir/out" 2>"$dir/err" || fail "files: exit $?: $(head -c 300 "$dir/err")"
cmp "$dir/out" $programs/files.out || fail "files: other output"
[[ $(<"$dir/run/files/f") == kept && $(head -c 29 "$dir/run/files/d" | tail -c 3) == abc ]] || fail "files: other files"
# with a closed stdin `get` fails on Linux, while wasmtime gives an empty one; with a directory it fails on both. Without any stream a file gets the number of none
for name in no-stdin closed-streams; do YA_ELAB=$lisp BASELINE=$compiler backend/baseline/lisp.sh "$programs/$name.scm" "$dir/run/$name" 2>"$dir/err" || fail "$name: $(<"$dir/err")"; done
YA_ELAB=$lisp BASELINE=$compiler backend/baseline/lisp.sh --wasm "$programs/no-stdin.scm" "$dir/run/no-stdin.wasm" 2>"$dir/err" || fail "no-stdin: $(<"$dir/err")"
says() { [[ $1 == 7 && $(<"$dir/out") == "$2" ]] || fail "no stdin: exit $1, $(<"$dir/out")"; }
got=0; (cd "$dir/run/files" && limited ../no-stdin <&-) >"$dir/out" || got=$?; says "$got" $'get: kind\nopen: none'
got=0; (cd "$dir/run/files" && limited ../no-stdin <.) >"$dir/out" || got=$?; says "$got" $'get: kind\nopen: none'
got=0; limited_to 1G 60 "$wasmtime" "$dir/run/no-stdin.wasm" <&- >"$dir/out" || got=$?; says "$got" $'get: Ok\nopen: other'
got=0; limited_to 1G 60 "$wasmtime" "$dir/run/no-stdin.wasm" <"$dir" >"$dir/out" || got=$?; says "$got" $'get: kind\nopen: other'
got=0; (cd "$dir/run/files" && limited bash -c 'exec ../closed-streams <&- >&- 2>&-') || got=$?
[[ $got == 0 && $(<"$dir/run/files/kept") == mine ]] || fail "closed streams: exit $got, $(<"$dir/run/files/kept")"
for d in root root/onefold one one/twofold two; do printf %s "$d" >"$dir/run/$d/f"; done
printf hidden >"$dir/run/root/one/f"
printf dot >"$dir/run/root/.f"
(cd "$dir/run" && limited_to 1G 60 "$wasmtime" --dir=root::. --dir=one::one --dir=two::/one/two/ paths.wasm) >"$dir/out" 2>"$dir/err" || fail "paths: exit $?: $(head -c 300 "$dir/err")"
cmp "$dir/out" backend/baseline/tests/paths.out || fail "paths: other output"
[[ $(<"$dir/run/one/new") == made ]] || fail "paths: no new file"
limited_to 1G 60 "$wasmtime" "$dir/run/paths.wasm" >"$dir/out" 2>"$dir/err" || fail "no paths: exit $?: $(head -c 300 "$dir/err")"
[[ $(grep -c ': denied$' "$dir/out") == 20 && $(grep -vc ': denied$' "$dir/out") == 1 ]] || fail "no paths: $(<"$dir/out")"
echo "baseline: $taken programs as modules, $refused refused as for an ELF and $other more; $runs do the same as their ELFs: OK"
