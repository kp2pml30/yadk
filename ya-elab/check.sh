#!/usr/bin/env bash
# The E8.3 gate: unit tests, the corpus round trip with the differential check against mm0-rs, and
# the negative controls
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/check.sh
fi

lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

"$lisp" ya-elab/unit.scm
# the lossless reader against read-ll on every tracked source
git ls-files -z -- '*.scm' >"$scratch/sources"
mapfile -d '' sources <"$scratch/sources"
((${#sources[@]} > 0)) || { echo "cst: no tracked .scm files" >&2; exit 1; }
"$lisp" ya-elab/cst-unit.scm "${sources[@]}"
bash ya-elab/tests/corpus.sh "$lisp" "$scratch"
bash ya-elab/tests/negative.sh "$lisp"
bash ya-elab/tests/holes.sh "$lisp" "$scratch"
bash ya-elab/tests/steps.sh "$lisp" "$scratch"
bash ya-elab/tests/simplify.sh "$lisp" "$scratch"
bash ya-elab/tests/word-norm.sh "$lisp" "$scratch"
bash ya-elab/tests/dummies.sh "$lisp" "$scratch"
bash ya-elab/tests/errors.sh "$lisp" "$scratch"
bash ya-elab/tests/fix.sh "$lisp" "$scratch"
bash ya-elab/tests/sx.sh "$lisp" "$scratch"
bash ya-elab/tests/sx-cc.sh "$lisp" "$scratch"
bash ya-elab/tests/sx-fe.sh "$lisp"
bash ya-elab/tests/sx-export.sh "$lisp"
bash ya-elab/tests/sx-rec.sh "$lisp"
bash work/SX/eval/check.sh
echo OK
