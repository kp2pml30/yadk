#!/usr/bin/env bash
# Random modules of WASM 1.0, each with a function `run` that ends: the result or the trap has to be that of wasmtime. They make 1 NaN of all, as WASM doesn't say which one an op gives
# Usage: fuzz.sh PARTS FROM COUNT [DIR], where PARTS has front, driver and baseline, FROM is the first seed, and DIR gets the modules that differ
# With wasm-tools and wasmtime as WASM_TOOLS and WASMTIME or in the PATH
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 4G "$@"
parts=$(realpath -- "$1") from=$2 count=$3 keep=${4:-}
[[ -z $keep ]] || { mkdir -p -- "$keep"; keep=$(realpath -- "$keep"); }
tools=${WASM_TOOLS:-wasm-tools} wasmtime=${WASMTIME:-wasmtime}
cd "$(dirname "$0")/../../.."
source frontend/wasmcc/build.sh
ulimit -c 0
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "fuzz: seed $seed: $*" >&2; [[ -z $keep ]] || cp -- "$dir/in.wasm" "$keep/$seed.wasm"; wrong=$((wrong + 1)); }
echo '(module (func (export "run") (result i64) (i64.const 0)))' >"$dir/exports.wat"
"$tools" parse "$dir/exports.wat" -o "$dir/exports.wasm"
off=()
for f in bulk-memory-enabled reference-types-enabled multi-value-enabled sign-extension-ops-enabled saturating-float-to-int-enabled simd-enabled relaxed-simd-enabled \
	tail-call-enabled threads-enabled exceptions-enabled gc-enabled memory64-enabled extended-const-enabled wide-arithmetic-enabled custom-page-sizes-enabled; do off+=("--$f" false); done
wrong=0 trapped=0 ended=0 skipped=0
for ((seed = from; seed < from + count; seed++)); do
	# the octets that smith makes its choices from
	LC_ALL=C awk -v s="$seed" 'BEGIN { srand(s); n = 500 + s * 37 % 9000; for (i = 0; i < n; i++) printf "%c", int(rand() * 256) }' >"$dir/seed"
	# most modules soon come to a trap, so every other one can't have any but the one for its fuel, and has more functions
	more=()
	((seed % 2)) || more=(--disallow-traps true --min-funcs 6 --min-types 4 --min-tables 1 --min-memories 1 --fuel 5000)
	"$tools" smith --exports "$dir/exports.wasm" "${off[@]}" "${more[@]}" --max-memories 1 --max-tables 1 --max-imports 0 --canonicalize-nans true --ensure-termination "$dir/seed" -o "$dir/in.wasm" 2>"$dir/err" \
		|| { skipped=$((skipped + 1)); continue; }
	if ! compile_module "$parts/front" "$parts/driver" "$parts/baseline" "$dir/in.wasm" "$dir/out" 2>"$dir/err"; then fail "refused: $(head -c 300 "$dir/err")"; continue; fi
	want=0 got=0
	timeout 20 "$wasmtime" run --invoke run "$dir/in.wasm" >"$dir/want" 2>"$dir/want-err" || want=$?
	timeout 20 "$dir/out" >"$dir/got" 2>"$dir/got-err" || got=$?
	((want == got)) || { fail "exit $got $(head -c 300 "$dir/got-err"), not $want: $(tail -n 1 "$dir/want-err")"; continue; }
	if ((want == 0)); then
		cmp -s "$dir/want" "$dir/got" || { fail "$(<"$dir/got"), not $(<"$dir/want")"; continue; }
		ended=$((ended + 1))
	else
		[[ $(grep -o 'wasm trap: .*' "$dir/want-err") == "$(<"$dir/got-err")" ]] || { fail "$(<"$dir/got-err"), not $(grep 'wasm trap' "$dir/want-err")"; continue; }
		trapped=$((trapped + 1))
	fi
done
echo "fuzz: seeds from $from on: $ended ended, $trapped traps, $skipped without a module, $wrong wrong"
((wrong == 0 && skipped * 10 <= count))
