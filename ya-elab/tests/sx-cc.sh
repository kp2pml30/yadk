#!/usr/bin/env bash
# SX compiler backend (work/SX/cc): the helper and emitter tests, and the ELF of the octet example,
# which must be the one of the untrusted mirror (`ex_elf.py` of branch byte-example, its sha256 below)
# Usage: sx-cc.sh YA-ELAB SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$(realpath "$2")/sx-cc
cd "$(dirname "$0")/../.."
mkdir -p "$s"

"$lisp" -I work ya-elab/tests/sx/cc/base.scm
"$lisp" -I work ya-elab/tests/sx/cc/emit.scm
"$lisp" -I work ya-elab/tests/sx/cc/image.scm "$s/ex.elf"
want=9d2f7c9f4f0e62933f2e67e5560cb8a7c66b306cf85e14394275ab6e0646228a
got=$(sha256sum "$s/ex.elf" | cut -d' ' -f1)
if [[ $got != "$want" ]]; then
	printf 'sx-cc: ELF of the octet example: sha256 %s, expected %s\n' "$got" "$want" >&2
	exit 1
fi
echo "sx-cc: OK"
