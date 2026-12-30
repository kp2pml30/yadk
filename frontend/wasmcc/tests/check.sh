#!/usr/bin/env bash
# The compiler for WASM: modules as text, whose output, status and trap have to be those of wasmtime; modules that are refused, with the reason; a host that isn't WASIp1;
# and random modules, valid ones and others
# Usage: check.sh [YA-ELAB [RANDOM]], where RANDOM is how many random modules there are, 200 if it is left out. WASMCC_DIR has the parts of the compiler if these are built.
# With wasm-tools and wasmtime as WASM_TOOLS and WASMTIME or in the PATH
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 8G "$@"
lisp=${1:-ya-elab} random=${2:-200}
export WASM_TOOLS=${WASM_TOOLS:-wasm-tools} WASMTIME=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../.."
source frontend/wasmcc/build.sh
ulimit -c 0
tests=frontend/wasmcc/tests
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "wasmcc: $*" >&2; exit 1; }
parts=${WASMCC_DIR:-$dir}
pids=()
[[ -x $parts/front ]] || { build_front "$parts/front" & pids+=($!); }
[[ -x $parts/baseline ]] || { build_baseline "$parts/baseline" & pids+=($!); }
[[ -s $parts/program ]] || { build_program "$parts/program" & pids+=($!); }
[[ -s $parts/driver ]] || { build_runtime "$parts/driver" run $tests/driver.myair & pids+=($!); }
for p in "${pids[@]}"; do wait "$p" || fail "a build ends with $?"; done

wrong=0
differs() { echo "wasmcc: $*" >&2; wrong=$((wrong + 1)); }
# NAME RUNTIME: dir/in.wat to an ELF, or its refusal in dir/refused
compiled() { "$WASM_TOOLS" parse "$dir/in.wat" -o "$dir/in.wasm" && compile_module "$parts/front" "$parts/$2" "$parts/baseline" "$dir/in.wasm" "$dir/out" 2>"$dir/refused"; }
# NAME RUNTIME STDIN [ARGUMENT ...]: with wasmtime's arguments
same() {
	local name=$1 stdin=$3 want=0 got=0 trap=
	compiled "$name" "$2" || { differs "$name: $(<"$dir/refused")"; return; }
	timeout 60 "$WASMTIME" run "${@:4}" "$dir/in.wasm" <"$stdin" >"$dir/want" 2>"$dir/want-err" || want=$?
	timeout 60 "$dir/out" <"$stdin" >"$dir/got" 2>"$dir/got-err" || got=$?
	((want == got)) || { differs "$name: status $got, not $want: $(head -c 300 "$dir/got-err")"; return; }
	cmp "$dir/want" "$dir/got" || { differs "$name: other output"; return; }
	if ((got == 134)); then
		trap=$(grep -o 'wasm trap: .*' "$dir/want-err")
		[[ $(<"$dir/got-err") == "$trap" ]] || differs "$name: $(<"$dir/got-err"), not $trap"
	elif [[ $2 == program ]]; then cmp "$dir/want-err" "$dir/got-err" || differs "$name: other output on stderr"; fi
}

count=0
for f in $tests/modules/*.wat; do cp -- "$f" "$dir/in.wat"; same "$f" driver /dev/null --invoke run; count=$((count + 1)); done
# each op from a float to an integer with a NaN, an infinity and the first floats that have no integer of the type
conversions() {
	local f i s x
	for f in f32 f64; do for i in i32 i64; do for s in s u; do
		case $f:$i:$s in
			f32:i32:s) x='-2147483904 2147483648' ;;
			f64:i32:s) x='-2147483649 2147483648' ;;
			*:i32:u) x='-1 4294967296' ;;
			f32:i64:s) x='-9223373136366403584 9223372036854775808' ;;
			f64:i64:s) x='-9223372036854777856 9223372036854775808' ;;
			*:i64:u) x='-1 18446744073709551616' ;;
		esac
		for x in nan -inf $x; do echo "(module (func (export \"run\") (result $i) ($i.trunc_${f}_$s ($f.const $x))))"; done
	done; done; done
}
while IFS= read -r text; do echo "$text" >"$dir/in.wat"; same "$text" driver /dev/null --invoke run; count=$((count + 1)); done < <(cat $tests/traps.txt; conversions)
# more than a pipe has at once
head -c 300001 /dev/zero | tr '\0' 'x' >"$dir/stdin"
printf 'a text\nwith lines\n' >>"$dir/stdin"
for f in $tests/programs/*.wat; do cp -- "$f" "$dir/in.wat"; same "$f" program "$dir/stdin"; count=$((count + 1)); done
bash $tests/ops.sh >"$dir/in.wat"; same ops.sh program /dev/null; count=$((count + 1))
bash $tests/large.sh 2100 >"$dir/in.wat"; same large.sh driver /dev/null --invoke run; count=$((count + 1))
echo '(module (func (export "other") (unreachable)))' >"$dir/in.wat"; same "without _start" program /dev/null; count=$((count + 1))
echo '(module (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32))) (memory (export "memory") 0) (func (export "_start") (call $exit (i32.const 3))) (func (export "_start\00") (call $exit (i32.const 5))))' >"$dir/in.wat"; same "a name with a 0 behind _start" program /dev/null; count=$((count + 1))
((wrong == 0)) || fail "$wrong of $count modules differ from wasmtime"
echo "wasmcc: $count modules do the same as in wasmtime"

# a status that Linux can't show is 1, as in wasmtime, which gives that from 126 on
for s in 0:0 3:3 125:125 255:255 256:1 257:1 65536:1 -1:1; do
	echo "(module (import \"wasi_snapshot_preview1\" \"proc_exit\" (func \$exit (param i32))) (memory (export \"memory\") 0) (func (export \"_start\") (call \$exit (i32.const ${s%:*}))))" >"$dir/in.wat"
	got=0
	compiled "proc_exit ${s%:*}" program || fail "proc_exit: $(<"$dir/refused")"
	timeout 60 "$dir/out" >"$dir/got" 2>&1 || got=$?
	((got == ${s#*:})) || fail "proc_exit ${s%:*}: status $got"
done

# wasmrun.sh: a program that writes its arguments, whose 1st one is its name, and ends with 3; compiled only once; and a refusal
cp -- $tests/args.wat "$dir/in.wat"
"$WASM_TOOLS" parse "$dir/in.wat" -o "$dir/in.wasm"
echo '(module (func (export "_start") (drop)))' >"$dir/other.wat"
"$WASM_TOOLS" parse "$dir/other.wat" -o "$dir/other.wasm"
run_cached() { got=0; WASMCC_DIR=$parts WASMRUN_CACHE=$dir/cache timeout 60 frontend/wasmcc/wasmrun.sh "$@" >"$dir/got" 2>&1 || got=$?; }
for i in 1 2; do
	run_cached "$dir/in.wasm" one 'two words' ''
	((got == 3)) && [[ $(tr '\0' '|' <"$dir/got") == 'in.wasm|one|two words||' ]] || fail "wasmrun.sh: status $got, $(<"$dir/got")"
	[[ $i != 1 ]] || find "$dir/cache" -type f -printf '%p %T@\n' >"$dir/cached"
done
find "$dir/cache" -type f -printf '%p %T@\n' | cmp - "$dir/cached" || fail "wasmrun.sh: a 2nd compilation"
(($(wc -l <"$dir/cached") == 1)) || fail "wasmrun.sh: not 1 file in the cache"
run_cached "$dir/other.wasm"
((got == 1)) && [[ $(<"$dir/got") == *"other.wasm: octet "* ]] || fail "wasmrun.sh: status $got for a refusal, $(<"$dir/got")"
# without a compiler nothing runs, not even what the cache has
mkdir "$dir/no-parts"
got=0
YA_ELAB=/nonexistent WASMCC_DIR=$dir/no-parts WASMRUN_CACHE=$dir/cache frontend/wasmcc/wasmrun.sh "$dir/in.wasm" >"$dir/got" 2>&1 || got=$?
((got != 0 && got != 3)) || fail "wasmrun.sh: status $got without a compiler"
# a link to it from elsewhere, and a module that is another one after its hash was taken: the cache must not have the 2nd one as the 1st one
ends_with() {
	echo "(module (import \"wasi_snapshot_preview1\" \"proc_exit\" (func \$exit (param i32))) (memory (export \"memory\") 0) (func (export \"_start\") (call \$exit (i32.const $1))))" >"$dir/ends.wat"
	"$WASM_TOOLS" parse "$dir/ends.wat" -o "$2"
}
mkdir "$dir/bin"
ln -s -- "$PWD/frontend/wasmcc/wasmrun.sh" "$dir/bin/wasmrun"
printf '#!/usr/bin/env bash\n%q "$@"\necho >>%q\n(($(wc -l <%q) != 2)) || cp -- %q %q\n' "$(command -v sha256sum)" "$dir/hashes" "$dir/hashes" "$dir/ends8.wasm" "$dir/ends.wasm" >"$dir/bin/sha256sum"
chmod +x "$dir/bin/sha256sum"
ends_with 7 "$dir/ends7.wasm"
ends_with 8 "$dir/ends8.wasm"
cp -- "$dir/ends7.wasm" "$dir/ends.wasm"
got=0
PATH=$dir/bin:$PATH WASMCC_DIR=$parts WASMRUN_CACHE=$dir/cache "$dir/bin/wasmrun" "$dir/ends.wasm" >"$dir/got" 2>&1 || got=$?
((got == 8)) || fail "wasmrun.sh: status $got of a module that changed, $(<"$dir/got")"
for i in 7 8; do
	run_cached "$dir/ends$i.wasm"
	((got == i)) || fail "wasmrun.sh: status $got, not $i, behind a module that changed"
done
echo "wasmcc: wasmrun.sh: OK"

bash $tests/hostile.sh "$parts"

count=0
while IFS=$'\t' read -r why text; do
	echo "$text" >"$dir/in.wat"
	want=$(sed -n "s/^(define $why [0-9]*) # //p" frontend/wasmcc/reasons.myair)
	got=0
	compiled "$text" driver || got=$?
	((got == 1)) && [[ $(<"$dir/refused") == *": $want" ]] || differs "$text: status $got, $(<"$dir/refused"), not $want"
	count=$((count + 1))
done <$tests/refused.txt
((wrong == 0)) || fail "$wrong of $count modules are not refused as they should"
echo "wasmcc: $count modules are refused with their reasons"

count=0
while IFS=$'\t' read -r status want text; do
	echo "$text" >"$dir/in.wat"
	got=0
	compiled "$text" driver || { differs "$text: $(<"$dir/refused")"; continue; }
	timeout 60 "$dir/out" >"$dir/got" 2>&1 || got=$?
	((got == status)) && [[ $(<"$dir/got") == "${want//@/$'\n'}" ]] || differs "$text: status $got, $(<"$dir/got")"
	count=$((count + 1))
done <$tests/hosts.txt
((wrong == 0)) || fail "$wrong of $count modules with the host of the tests are wrong"
echo "wasmcc: $count modules with another host"

((random == 0)) || {
	bash $tests/fuzz.sh "$parts" 1 "$random"
	bash $tests/broken.sh "$parts" 1 $((random / 20 + 1))
}
echo "wasmcc: OK"
