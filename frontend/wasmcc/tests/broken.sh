#!/usr/bin/env bash
# Random modules of WASM 1.0, floats too, as they are and with 1 or 2 octets changed: the front has to refuse those that wasm-tools finds not valid, and no others.
# A valid one may still be refused for a reason from 48 on, which are those of the compiler
# Usage: broken.sh PARTS FROM COUNT [DIR], where PARTS has front and driver, FROM is the first seed, and DIR gets the modules that differ. With wasm-tools as WASM_TOOLS or in the PATH
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 4G "$@"
parts=$(realpath -- "$1") from=$2 count=$3 keep=${4:-}
[[ -z $keep ]] || { mkdir -p -- "$keep"; keep=$(realpath -- "$keep"); }
tools=${WASM_TOOLS:-wasm-tools}
ulimit -c 0
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
off=()
for f in bulk-memory-enabled reference-types-enabled multi-value-enabled sign-extension-ops-enabled saturating-float-to-int-enabled simd-enabled relaxed-simd-enabled \
	tail-call-enabled threads-enabled exceptions-enabled gc-enabled memory64-enabled extended-const-enabled wide-arithmetic-enabled custom-page-sizes-enabled; do off+=("--$f" false); done
changes=30 wrong=0 valid=0 broken=0
for ((seed = from; seed < from + count; seed++)); do
	LC_ALL=C awk -v s="$seed" 'BEGIN { srand(s); n = 300 + s * 37 % 3000; for (i = 0; i < n; i++) printf "%c", int(rand() * 256) }' >"$dir/seed"
	"$tools" smith "${off[@]}" --max-memories 1 --max-tables 1 --max-imports 6 --export-everything true "$dir/seed" -o "$dir/whole.wasm"
	n=$(stat -c %s "$dir/whole.wasm")
	RANDOM=$seed
	for ((i = 0; i <= changes; i++)); do
		cp -- "$dir/whole.wasm" "$dir/in.wasm"
		for ((j = 0; j < (i + 1) / 2 && j < 2; j++)); do
			printf '%b' "\\x$(printf %02x $((RANDOM % 256)))" | dd of="$dir/in.wasm" bs=1 seek=$(((RANDOM * 32768 + RANDOM) % n)) conv=notrunc status=none
		done
		want=1 got=0
		"$tools" validate --features=wasm1 "$dir/in.wasm" 2>"$dir/want" || want=0
		cat -- "$parts/driver" "$dir/in.wasm" | "$parts/front" 2>"$dir/got" >/dev/null || got=$?
		why=0
		((got != 1)) || { line=$(<"$dir/got"); why=$((16#${line:14:2})); }
		if ((got > 1 || want != (why == 0 || why >= 48))); then
			echo "broken: seed $seed, change $i: status $got, reason $why; wasm-tools: $(tail -n 1 "$dir/want")" >&2
			[[ -z $keep ]] || cp -- "$dir/in.wasm" "$keep/$seed-$i.wasm"
			wrong=$((wrong + 1))
		fi
		if ((want)); then valid=$((valid + 1)); else broken=$((broken + 1)); fi
	done
done
echo "broken: seeds from $from on: $valid valid modules and $broken others, $wrong wrong"
((wrong == 0))
