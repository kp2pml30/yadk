#!/usr/bin/env bash
# The E8.3 gate: unit tests, the corpus round trip with the differential check against mm0-rs, and
# the negative controls
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/check.sh
fi

package=$(nix build --no-link --print-out-paths .#ya-lisp)
lisp=$package/bin/ya-lisp
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

"$lisp" ya-elab/unit.scm
bash ya-elab/tests/corpus.sh "$lisp" "$scratch"
bash ya-elab/tests/negative.sh "$lisp"
echo OK
