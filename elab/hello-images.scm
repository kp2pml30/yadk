# The hello compiler's theorems (ELABORATOR.md E8.7): the committed example/hello/images, whose generator
# makes them, checked against its images.mm0. The gate runs it next to a tree with the committed libraries
# and a copy of the roots (elab/hello/check.sh)
#   ya-lisp hello-images.scm check --out FILE.mmu [--param octet|table|swap]

(import (core file) (core main) (prefix (only (example hello images) F) images:))

(define P (proof-file "../example/hello/images.mm0"))

(import-unit P images:F)

(define main (proof-main P))
