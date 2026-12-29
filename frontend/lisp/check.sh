#!/usr/bin/env bash
# The compiled Lisp: its expander, its pushing and its second pass; ya-lisp against its meaning; and the free meaning against the eager one
# Usage: check.sh [--quick], which leaves out lower.sh, 4 of its 9 minutes
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash frontend/lisp/check.sh "$@"
fi
[[ $# == 0 || $* == --quick ]] || { echo "usage: check.sh [--quick]" >&2; exit 2; }

elab=$(nix build --no-link --print-out-paths .#ya-elab)
bash frontend/lisp/tests/self-nat.sh "$elab/bin/ya-elab"
bash frontend/lisp/tests/expand.sh "$elab/bin/ya-elab"
"$elab/bin/ya-elab" -I . frontend/lisp/tests/pushed.scm 1 300
[[ ${1:-} == --quick ]] || bash frontend/lisp/tests/lower.sh "$elab/bin/ya-elab" 1 60
bash frontend/lisp/tests/lower-wasm.sh "$elab/bin/ya-elab"
bash frontend/lisp/tests/lispc.sh "$elab/bin/ya-elab"
bash frontend/lisp/tests/integers.sh "$elab/bin/ya-elab"
bash frontend/lisp/tests/bits.sh "$elab/bin/ya-elab"
bash frontend/lisp/tests/strings.sh "$elab/bin/ya-elab"
bash frontend/lisp/tests/core.sh "$elab/bin/ya-elab"
bash frontend/lisp/tests/core-collector.sh "$elab/bin/ya-elab"
bash frontend/lisp/tests/files.sh "$elab/bin/ya-elab"
package=$(nix build --no-link --print-out-paths .#ya-lisp)
bash frontend/lisp/tests/calls.sh "$package/bin/ya-lisp"
bash frontend/lisp/tests/diff.sh "$package/bin/ya-lisp" 1 200 2
"$package/bin/ya-lisp" -I . frontend/lisp/tests/free.scm 1 300
