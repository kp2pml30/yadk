#!/usr/bin/env bash
# The model of the bottom subset and backend/BACKEND against the CPU: programs run by an interpreter and as ELFs (cpu/cpu.py)
# Usage: cpu.sh YA-ELAB SCRATCH BACKEND, BACKEND amd64-bootstrap or amd64-baseline
set -euo pipefail
lisp=$(realpath "$1")
s=$(realpath "$2")/cpu-$3
cd "$(dirname "$0")/../.."
mkdir -p "$s"
ulimit -c 0
exec python3 -I elab/tests/cpu/cpu.py "$lisp" "$s" "$3"
