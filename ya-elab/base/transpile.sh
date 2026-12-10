#!/usr/bin/env bash
# The R0.2b and R0.2c base of the transpiled gates (ELABORATOR.md E8.9): the import closures of the
# files ya-elab/base/roots.txt lists, transpiled from work/ into OUT, libraries (base R0.2b ...)
#   ya-elab/base/transpile.sh TRANSPILER OUT [ARG ...]    ARG are mm1-transpile's (--report ...)
set -euo pipefail
cd "$(dirname "$0")/../.."
transpile=$1 out=$2
shift 2
args=()
while read -r f; do
	[[ $f == \#* || -z $f ]] || args+=(--root "$f")
done <ya-elab/base/roots.txt
"$transpile" "${args[@]}" --own work --out "$out" --name base "$@"
