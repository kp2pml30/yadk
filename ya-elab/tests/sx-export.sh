#!/usr/bin/env bash
# SX export (work/SX/export): the refusals, the committed .mm0 of the test units as the export prints them, and
# the pilot's defs computing as A's Lisp; their proofs are the corpus tasks SX-export, SX-export-reuse and SX-pilot
# Usage: sx-export.sh YA-ELAB
set -euo pipefail
lisp=$(realpath "$1")
cd "$(dirname "$0")/../.."

"$lisp" -I work -I ya-elab ya-elab/tests/sx-export/unit.scm
"$lisp" -I work -I ya-elab ya-elab/tests/sx-export/mm0.scm
"$lisp" -I work -I ya-elab ya-elab/tests/sx-export/eval.scm
"$lisp" -I work -I ya-elab ya-elab/tests/sx-cc-export/mm0.scm
echo "sx-export: OK"
