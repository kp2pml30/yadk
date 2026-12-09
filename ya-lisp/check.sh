#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-lisp/check.sh
fi

package=$(nix build --no-link --print-out-paths .#ya-lisp)
export PATH="$package/bin:$PATH"
bash ya-lisp/regression/reader.sh "$package/bin/ya-lisp"
bash ya-lisp/regression/load.sh "$package/bin/ya-lisp"

# Owl's runner writes under its source root. Test a private working copy.
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
git ls-files -z -- ya-lisp | tar -cf - --null -T - | tar -xf - -C "$scratch"
(
	cd "$scratch/ya-lisp"
	make bin/vm
	# tests/hashbang.sh prefixes the binary path with the working directory
	ln -s "$package/bin/ya-lisp" bin/ya-lisp
	sh tests/run all bin/ya-lisp
)

bash tools/tests/purity.sh
ya-lisp tools/purity.scm tools/mkmm0.scm
bash tools/tests/mkmm0-compare.sh
echo OK
