# M-hello.1's images, the hello compiler's theorems (ELABORATOR.md E8.7): work/'s committed
# M-hello.1/compose/images, whose generator makes them, checked against compose/images.mm0. The gate
# runs it next to a tree with the committed libraries and a copy of work/ (ya-elab/hello/check.sh)
#   ya-lisp hello-images.scm check --out FILE.mmu [--param octet|table|swap]

(import (core file) (core main) (prefix (only (M-hello.1 compose images) F) images:))

(define P (proof-file "../work/M-hello.1/compose/images.mm0"))

(import-unit P images:F)

(define main (proof-main P))
