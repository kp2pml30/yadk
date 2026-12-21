#!/usr/bin/env bash
# SX recursion tools (work/SX/rec): the committed .mm0 of the case-equation units as their generators print them;
# their proofs are the corpus task SX-rec-cases
# Usage: sx-rec.sh YA-ELAB
set -euo pipefail
lisp=$(realpath "$1")
cd "$(dirname "$0")/../.."

"$lisp" -I work -I . -I ya-elab ya-elab/tests/sx-rec/cases-mm0.scm
echo "sx-rec: OK"
