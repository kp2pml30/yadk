#!/usr/bin/env bash
# The SX frontend (work/SX/cc/fe) against the old R3.1.3 defs, evaluated by ya-elab/tests/sx/oracle.scm
# Usage: sx-fe.sh YA-ELAB
set -euo pipefail
lisp=$(realpath "$1")
cd "$(dirname "$0")/../.."
"$lisp" -I work -I . -I ya-elab/tests/sx ya-elab/tests/sx/fe.scm
