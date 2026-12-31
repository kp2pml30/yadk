#!/usr/bin/env bash
# Whether ../proof/code.{scm,mm0} are the source of the compiler as terms, or with --write writes them. TEXT is the source as YAIR text, if it is there already
# Usage: code.sh [YA-ELAB [--write | TEXT]]
set -euo pipefail
lisp=${1:-ya-elab} text=${2:-}
[[ -z $text || $text == --write ]] || text=$(realpath -- "$text")
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
sources=(libs/yair/yart/heap_v01/classes.myair backend/baseline/{parts,arena,start,alone,main,loop,amd64,wasm,objects,lisp}.myair)
write=()
if [[ -z $text || $text == --write ]]; then
	[[ -z $text ]] || write=(--write)
	text=$dir/text
	"$lisp" -I elab -I . frontend/myair/main.scm "${sources[@]}" >"$text"
fi
"$lisp" -I elab -I . frontend/myair/main.scm --notes "${sources[@]}" >"$dir/notes"
"$lisp" -I elab -I . backend/baseline/tests/code.scm "${write[@]}" "$text" "$dir/notes" || { echo "code: write them again with code.sh YA-ELAB --write" >&2; exit 1; }
