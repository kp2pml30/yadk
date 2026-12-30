#!/usr/bin/env bash
# The E8.3 gate: unit tests, the corpus round trip with the differential check against mm0-rs, and
# the negative controls; then the gates of the MMU (out) and of example/sum (r111)
set -euo pipefail
cd "$(dirname "$0")/.."
source elab/signals.sh
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash elab/check.sh
fi

lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
# for sx-text.sh; set it empty in a repository without that commit
export YA_NEED_CERTIFIED=${YA_NEED_CERTIFIED-1}

"$lisp" elab/unit.scm
# the lossless reader against read-ll on every tracked source
git ls-files -z -- '*.scm' >"$scratch/sources"
mapfile -d '' sources <"$scratch/sources"
((${#sources[@]} > 0)) || { echo "cst: no tracked .scm files" >&2; exit 1; }
"$lisp" elab/cst-unit.scm "${sources[@]}"
bash elab/tests/corpus.sh "$lisp" "$scratch"
bash elab/tests/negative.sh "$lisp"
bash elab/tests/mm0-join.sh "$lisp" mm0-rs
bash elab/tests/stale.sh "$lisp" "$scratch"
bash elab/tests/capture.sh "$lisp" "$scratch"
bash elab/tests/holes.sh "$lisp" "$scratch"
bash elab/tests/steps.sh "$lisp" "$scratch"
bash elab/tests/simplify.sh "$lisp" "$scratch"
bash elab/tests/word-norm.sh "$lisp" "$scratch"
bash elab/tests/lia.sh "$lisp" "$scratch"
bash elab/tests/collect.sh "$lisp" "$scratch"
bash elab/tests/gather.sh "$lisp" "$scratch"
bash elab/tests/disjunction.sh "$lisp" "$scratch"
bash elab/tests/dummies.sh "$lisp" "$scratch"
bash elab/tests/conv.sh "$lisp" "$scratch"
bash elab/tests/thm-jobs.sh "$lisp" "$scratch"
bash elab/tests/thm-cache.sh "$lisp" "$scratch"
bash elab/tests/kept.sh "$lisp" "$scratch"
bash elab/tests/errors.sh "$lisp" "$scratch"
bash elab/tests/fix.sh "$lisp" "$scratch"
bash elab/tests/sx.sh "$lisp" "$scratch"
bash elab/tests/sx-cc.sh "$lisp" "$scratch"
bash elab/tests/sxc.sh "$lisp" "$scratch"
bash elab/tests/cpu.sh "$lisp" "$scratch"
bash elab/tests/object.sh "$lisp" "$scratch"
bash backend/collector/tests/check.sh "$lisp"
bash elab/tests/sx-baseline.sh "$lisp" "$scratch"
bash elab/tests/sx-fe.sh "$lisp"
bash elab/tests/sx-export.sh "$lisp"
bash elab/tests/sx-rec.sh "$lisp"
bash elab/tests/pipeline.sh "$lisp"
bash elab/tests/sx-text.sh "$lisp" "$scratch"
bash elab/tests/yair-text.sh "$lisp" "$scratch"
bash elab/tests/wasm-binary.sh "$lisp" "$scratch"
bash bootstrap/sx/eval/check.sh
python3 -I model/amd64/cpu.py
bash elab/out/check.sh
bash elab/r111/check.sh --test
echo OK
