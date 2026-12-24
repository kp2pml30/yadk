#!/usr/bin/env bash
# parts.myair is what parts.scm writes, and no large input takes more of the arena than its part, as an ELF and, up to 30,000 records, as
# records of each rank
# Usage: parts.sh [YA-ELAB [RECORDS [all]]], where `all` prints each run: the shape, the output's kind, octets of the input, then used octets and
# the part of the output, the changes and the open branches, for 64 of the input
set -euo pipefail
lisp=${1:-ya-elab} records=${2:-1000} all=${3:-}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "parts: $*" >&2; exit 1; }
src=backend/baseline
sources=($src/{loop,amd64,objects,lisp}.myair)

"$lisp" -I elab -I . $src/parts.scm $src/{arena,main}.myair "${sources[@]}" >"$dir/parts.myair"
cmp "$dir/parts.myair" $src/parts.myair || fail "write parts.myair again: parts.scm $src/{arena,main,loop,amd64,objects,lisp}.myair"

# NAME FILE ...: the program of the files
build() {
	"$lisp" -I elab -I . frontend/myair/main.scm "${@:2}" >"$dir/$1.yair"
	"$lisp" -I elab -I . cmd/yc.scm "$dir/$1.yair" "$dir/$1"
	chmod +x "$dir/$1"
}
build usage $src/{parts,arena}.myair $src/tests/usage.myair "${sources[@]}"
build shape $src/tests/shape.myair

count=0
# TO ...: all shapes with the outputs TO that their rank can have
run() {
	local name rank to octets out out_part log log_part open open_part got
	while read -r name rank _; do
		"$dir/shape" <"$dir/shapes/$name" >"$dir/in"
		octets=$(stat -c %s "$dir/in")
		for to; do
			((to <= rank + 1)) || continue
			printf '%b' "\\x0$to" | dd of="$dir/in" bs=1 seek=24 conv=notrunc status=none
			got=0
			"$dir/usage" <"$dir/in" >"$dir/used" || got=$?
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
((records <= 30000)) || "$lisp" -I . $src/tests/shapes.scm "$dir/shapes" 30000
run 1 2
echo "parts: $count runs with shapes of $records records in their parts: OK"
