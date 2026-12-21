#!/usr/bin/env bash
# The SX frontend (bootstrap/sx-compiler/src/fe) against the old R3.1.3 defs, evaluated by elab/tests/sx/oracle.scm
# Usage: sx-fe.sh YA-ELAB
set -euo pipefail
lisp=$(realpath "$1")
cd "$(dirname "$0")/../.."
"$lisp" -I work -I . -I elab/tests/sx elab/tests/sx/fe.scm
