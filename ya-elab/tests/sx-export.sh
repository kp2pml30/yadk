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
# a name declared in 2 units of 1 import tree clashes once both are imported
dups=$(cat work/SX/enc/*.mm0 work/SX/rec/*.mm0 work/SX/export/*.mm0 work/SX/cc/pilot/*.mm0 work/SX/cc/full/*.mm0 work/SX/cc/full/*/*.mm0 |
	grep -oE '^(def|theorem|term|axiom) [A-Za-z0-9_]+' | awk '{print $2}' | sort | uniq -d)
if [ -n "$dups" ]; then echo "sx-export: declared twice: $dups" >&2; exit 1; fi
echo "sx-export: OK"
