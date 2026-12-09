#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-lisp/check.sh
fi

package=$(nix build --no-link --print-out-paths .#ya-lisp)
export PATH="$package/bin:$PATH"
bash ya-lisp/regression/reader.sh "$package/bin/ya-lisp"

# Owl's runner writes under its source root. Test a private working copy.
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
git ls-files -z -- ya-lisp | tar -cf - --null -T - | tar -xf - -C "$scratch"
(
	cd "$scratch/ya-lisp"
	make bin/vm
	sh tests/run all "$package/bin/ya-lisp"
)

ya-lisp tools/purity.scm tools/tests/purity/good.scm
if ya-lisp tools/purity.scm tools/tests/purity/bad.scm; then
	echo 'purity checker accepted the negative fixture' >&2
	exit 1
fi
ya-lisp tools/purity.scm tools/mkmm0.scm
bash tools/tests/mkmm0-compare.sh
echo OK
