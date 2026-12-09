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
	# The seed is the fixed point: it compiles the sources back to itself, wherever it runs from
	(cd .. && ya-lisp/bin/vm ya-lisp/fasl/init.fasl --bootstrap ya-lisp/ol.scm -o ya-lisp/fasl/fixpoint.fasl)
	cmp fasl/init.fasl fasl/fixpoint.fasl
	sh tests/run "$package/bin/ya-lisp"
	# the store's node limit, made small
	cc -std=c23 -O2 -DMAXNODES=4095 -o bin/vm-small c/ovm.c c/store.c
	code=0
	full=$(bin/vm-small fasl/init.fasl regression/store-full.scm 2>&1) || code=$?
	[[ $code == 1 && $full == 'error: term store full' ]] || { echo "store-full: $code $full" >&2; exit 1; }
)

bash tools/tests/mkmm0-compare.sh
echo OK
