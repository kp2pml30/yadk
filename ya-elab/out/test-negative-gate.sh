#!/usr/bin/env bash
# A failed process is not evidence that it rejected the intended proof
set -euo pipefail
cd "$(dirname "$0")/../.."
source ya-elab/proof-gate.sh
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
for YA_MMB in direct ours mm0-rs; do
	if [[ $YA_MMB == ours ]]; then expected='word_sumSafe: not a proof: (sumNonvac'; else expected='incorrect number of term arguments'; fi
	check() { mmb_rejected "$s/log" "$1" 'word_sumSafe: not a proof: (sumNonvac' 'incorrect number of term arguments'; }
	printf 'error: %s\n' "$expected" >"$s/log"
	check 1
	if check 137; then echo 'signal mistaken for rejection' >&2; exit 1; fi
	printf 'error: cannot write proof.mmb\n' >"$s/log"
	if check 1; then echo 'write failure mistaken for rejection' >&2; exit 1; fi
done
