#!/usr/bin/env bash
# The model of the bottom subset and backend/amd64-baseline against the CPU: programs run by an interpreter and as ELFs
# (cpu/cpu.py)
# Usage: cpu.sh YA-ELAB SCRATCH
set -euo pipefail
source "$(dirname "$0")/../limited.sh"
limit_script 8G "$@"
lisp=$(realpath "$1")
s=$(realpath "$2")/cpu
cd "$(dirname "$0")/../.."
mkdir -p "$s"
ulimit -c 0
exec python3 -I elab/tests/cpu/cpu.py "$lisp" "$s"
