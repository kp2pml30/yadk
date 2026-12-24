#!/usr/bin/env bash
# Time and memory of the baseline compiler for the shapes of shapes.scm: for each a line with its name, RECORDS, how many records it has,
# octets of the input and of the output, microseconds and KB. The time is that of the fastest run, from the start of the process to its end,
# with the output to a file
# Usage: numbers.sh YA-ELAB RECORDS ...
set -euo pipefail
lisp=$1
shift
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
src=backend/baseline
"$lisp" -I elab -I . frontend/myair/main.scm $src/{parts,arena,main,loop,amd64,objects}.myair >"$dir/baseline.yair"
"$lisp" -I elab -I . cmd/yc.scm "$dir/baseline.yair" "$dir/baseline"
chmod +x "$dir/baseline"
mkdir "$dir/shapes"
for n; do
	"$lisp" -I . $src/tests/shapes.scm "$dir/shapes" "$n"
	runs=$((n < 100000 ? 20 : 3))
	for plan in "$dir"/shapes/*.plan; do
		$src/tests/shape.sh "${plan%.plan}" >"$dir/in"
		best=
		for ((i = 0; i < runs; i++)); do
			from=${EPOCHREALTIME/./}
			"$dir/baseline" <"$dir/in" >"$dir/out"
			took=$((${EPOCHREALTIME/./} - from))
			[[ -n $best ]] && ((took >= best)) || best=$took
		done
		env time -o "$dir/kb" -f %M "$dir/baseline" <"$dir/in" >"$dir/out"
		echo "$(basename "$plan" .plan) $n $(awk '{ n += $2 * $3 } END { print n }' "$plan") $(stat -c %s "$dir/in") $(stat -c %s "$dir/out") $best $(<"$dir/kb")"
	done
done
