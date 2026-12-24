#!/usr/bin/env bash
# The expander of the compiled Lisp, and ya-lisp against its meaning
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash frontend/lisp/check.sh
fi

package=$(nix build --no-link --print-out-paths .#ya-elab)
bash frontend/lisp/tests/expand.sh "$package/bin/ya-elab"
package=$(nix build --no-link --print-out-paths .#ya-lisp)
bash frontend/lisp/tests/diff.sh "$package/bin/ya-lisp" 1 200 2
