#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash bootstrap/lisp/check.sh
fi

package=$(nix build --no-link --print-out-paths .#ya-lisp)
export PATH="$package/bin:$PATH"
bash bootstrap/lisp/regression/reader.sh "$package/bin/ya-lisp"
bash bootstrap/lisp/regression/entry.sh "$package/bin/ya-lisp"
bash bootstrap/lisp/regression/hash.sh "$package/bin/ya-lisp"
bash bootstrap/lisp/regression/library-cache.sh "$package/bin/ya-lisp"
bash bootstrap/lisp/regression/cache-sweep.sh "$package/bin/ya-lisp"
bash bootstrap/lisp/regression/many-arguments.sh "$package/bin/ya-lisp"
bash bootstrap/lisp/regression/call-moves.sh "$package/bin/ya-lisp"
bash bootstrap/lisp/regression/profile.sh "$package/bin/ya-lisp"
"$package/bin/ya-lisp" bootstrap/lisp/regression/fasl-properties.scm
"$package/bin/ya-lisp" bootstrap/lisp/regression/string-equality.scm
"$package/bin/ya-lisp" bootstrap/lisp/regression/heap.scm

# Owl's runner and the build write under the source root. Use a private working copy.
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
git ls-files -z -- bootstrap/lisp | tar -cf - --null -T - | tar -xf - -C "$scratch"
(
	cd "$scratch/bootstrap/lisp"
	make bin/vm
	bash regression/lifecycle.sh "$package/bin/ya-lisp"
	bash regression/par.sh "$package/bin/ya-lisp"
	# The seed is the fixed point: it compiles the sources back to itself, wherever it runs from
	(cd ../.. && bootstrap/lisp/bin/vm bootstrap/lisp/fasl/init.fasl --bootstrap bootstrap/lisp/ol.scm -o bootstrap/lisp/fasl/fixpoint.fasl)
	cmp fasl/init.fasl fasl/fixpoint.fasl
	mkdir map-test
	(cd map-test
		lisp="$package/bin/ya-lisp"; maps=../regression/fasl-maps.scm
		"$lisp" "$maps" root sym-z sym-a sym-q
		"$lisp" "$maps" other sym-q sym-a sym-z
		cmp root other
		"$lisp" "$maps" read unrelated sym-q sym-z sym-a)
	bash regression/cache.sh "$package/bin/ya-lisp" bin/vm
	sh tests/run "$package/bin/ya-lisp"
	# --preload: a library compiled into an image is used while its source is the same, else loaded
	# from the source
	mkdir -p pre/x
	printf '(define-library (x lib) (import (owl toplevel)) (export v) (begin (define v 1)))\n' >pre/x/lib.scm
	printf '(import (x lib))\n' >pre/preload.scm
	printf '(import (owl toplevel) (x lib))\n(define (main sys) (debug-print v) 0)\n' >pre/main.scm
	"$package/bin/ya-lisp" --preload pre/preload.scm -o pre/image.fasl
	got=$(bin/vm pre/image.fasl pre/main.scm 2>&1) && [[ $got == 1 ]] || { echo "preload: the preloaded library" >&2; exit 1; }
	printf '(define-library (x lib) (import (owl toplevel)) (export v) (begin (define v 2)))\n' >pre/x/lib.scm
	got=$(bin/vm pre/image.fasl pre/main.scm 2>&1) && [[ $got == 2 ]] || { echo "preload: a changed source is not loaded" >&2; exit 1; }
	# the store's node limit, made small
	cc -std=c23 -O2 -DMAXNODES=4095 -o bin/vm-small c/*.c
	code=0
	full=$(bin/vm-small fasl/init.fasl regression/store-full.scm 2>&1) || code=$?
	[[ $code == 1 && $full == 'error: term store full' ]] || { echo "store-full: $code $full" >&2; exit 1; }
)

bash tools/tests/mkmm0-compare.sh
echo OK
