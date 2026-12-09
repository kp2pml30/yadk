#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-lisp/check.sh
fi

package=$(nix build --no-link --print-out-paths .#ya-lisp)
export PATH="$package/bin:$PATH"
bash ya-lisp/regression/reader.sh "$package/bin/ya-lisp"
bash ya-lisp/regression/entry.sh "$package/bin/ya-lisp"

# Owl's runner and the build write under the source root. Use a private working copy.
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
git ls-files -z -- ya-lisp | tar -cf - --null -T - | tar -xf - -C "$scratch"
(
	cd "$scratch/ya-lisp"
	make bin/vm
	# The seed is the fixed point: it compiles the sources back to itself
	bin/vm fasl/init.fasl --bootstrap owl/ol.scm -o fasl/fixpoint.fasl
	cmp fasl/init.fasl fasl/fixpoint.fasl
	sh tests/run "$package/bin/ya-lisp"
)

bash tools/tests/mkmm0-compare.sh
echo OK
