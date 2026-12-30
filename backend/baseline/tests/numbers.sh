#!/usr/bin/env bash
# Time and memory of the baseline compiler for the shapes of shapes.scm: for each a line with its name, RECORDS, how many records it has,
# octets of the input and of the output, microseconds and KB. The time is that of the fastest run, from the start of the process to its end,
# with the output to a file
# Usage: numbers.sh YA-ELAB RECORDS ...
set -euo pipefail
source "$(dirname "$0")/../../../elab/limited.sh"
limit_script 8G "$@"
lisp=$1
shift
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
src=backend/baseline
# NAME FILE ...: the program of the files
build() {
	"$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$dir/$1.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/$1.yair" "$dir/$1"
	chmod +x "$dir/$1"
}
build baseline libs/yair/yart/heap_v01/classes.myair $src/{parts,arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair
build shape $src/tests/shape.myair
mkdir "$dir/shapes"
for n; do
	"$lisp" -I . $src/tests/shapes.scm "$dir/shapes" "$n"
	runs=$((n < 100000 ? 20 : 3))
	while read -r name _ count; do
		"$dir/shape" <"$dir/shapes/$name" >"$dir/in"
		best=
		for ((i = 0; i < runs; i++)); do
			from=${EPOCHREALTIME/./}
			"$dir/baseline" <"$dir/in" >"$dir/out"
			took=$((${EPOCHREALTIME/./} - from))
			[[ -n $best ]] && ((took >= best)) || best=$took
		done
		env time -o "$dir/kb" -f %M "$dir/baseline" <"$dir/in" >"$dir/out"
		echo "$name $n $count $(stat -c %s "$dir/in") $(stat -c %s "$dir/out") $best $(<"$dir/kb")"
	done <"$dir/shapes/shapes"
done
