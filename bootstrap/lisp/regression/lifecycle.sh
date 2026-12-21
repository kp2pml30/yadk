#!/usr/bin/env bash
# VMs in 1 process: 2 one after another, then 2 at once on 2 threads, under ASan and under TSan,
# each writing what a run of its program by LISP writes. Run from bootstrap/lisp/ with the seed image
set -euo pipefail

lisp=$(realpath "$1")
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export YA_LISP_CACHE=

"$lisp" regression/lifecycle-a.scm "$out/a"
"$lisp" regression/lifecycle-b.scm "$out/b"
for san in address thread; do
	cc -std=c23 -O1 -g -fsanitize=$san -DYA_LISP_NO_MAIN -DYA_IMAGE='"../fasl/init.fasl"' \
		-o "$out/vm-$san" c/*.c regression/vm-lifecycle.c
	rm -f "$out"/[0-9]
	"$out/vm-$san" regression/lifecycle-a.scm "$out/1" regression/lifecycle-b.scm "$out/2" \
		regression/lifecycle-a.scm "$out/3" regression/lifecycle-b.scm "$out/4"
	for i in 1 3; do cmp "$out/a" "$out/$i"; done
	for i in 2 4; do cmp "$out/b" "$out/$i"; done
done
echo "lifecycle: OK"
