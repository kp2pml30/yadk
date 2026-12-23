#!/usr/bin/env bash
# The conversions of (core conv), and that the time of one grows with the depth of its terms, not with the square
# of it, which would take many minutes here
# Usage: conv.sh YA-LISP SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$2/conv
cd "$(dirname "$0")/../.."
mkdir -p "$s/tree"
ln -s "$PWD"/elab/{core,mm0,out} "$s/tree/"
cp elab/tests/conv/conv.scm "$s/tree/"
cd "$s/tree"
"$lisp" conv.scm
code=0
timeout 60 "$lisp" conv.scm deep || code=$?
[[ $code == 0 ]] || { echo "conv: a nest of 100000: exit $code" >&2; exit 1; }
echo 'conv: as expected, a deep one too'
