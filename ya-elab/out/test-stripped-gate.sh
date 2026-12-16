#!/usr/bin/env bash
# A different sharing choice can verify but must fail the stripped-MMB comparison
set -euo pipefail
cd "$(dirname "$0")/../.."
source ya-elab/proof-gate.sh
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
lisp=our_writer rs=(run_reference reference_writer) ours_limit=()
run_reference() { "$@"; }
our_writer() { [[ $1 == ya-elab/mmu-mmb.scm && $2 == "$s/test.mmu" && $4 == --strip ]] && printf '%s' "$ours" >"$3"; }
reference_writer() { [[ $1 == compile && $2 == -q && $3 == -s && $4 == "$s/test.mmu" ]] && printf abc >"$5"; }
ours=abc
compare_stripped_mmb "$s/test.mmu"
ours=abd
if compare_stripped_mmb "$s/test.mmu"; then echo 'different stripped files accepted' >&2; exit 1; fi
printf abc >"$s/given.mmb"
compare_stripped_mmb "$s/test.mmu" "$s/given.mmb"
printf abd >"$s/given.mmb"
if compare_stripped_mmb "$s/test.mmu" "$s/given.mmb"; then echo 'different given file accepted' >&2; exit 1; fi
our_writer() { return 1; }
if compare_stripped_mmb "$s/test.mmu"; then echo 'writer failure accepted' >&2; exit 1; fi
our_writer() { return 124; }
if compare_stripped_mmb "$s/test.mmu" 2>"$s/log"; then echo 'writer timeout accepted' >&2; exit 1; fi
grep -Fxq 'stripped MMB: our writer failed: exit 124 (timeout)' "$s/log"
