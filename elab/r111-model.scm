# The sum example (ELABORATOR.md E8.8, E8.9): its committed libraries (example/sum) on those of logic/:
# no frozen library. The verdict is mm0-c on the output against its own model.mm0,
# joined (r111/check.sh)
#   ya-lisp elab/r111-model.scm check --out FILE.mmu

(import (core file) (core main) (prefix (only (example sum model) F) model:))

(define P (proof-file "../example/sum/model.mm0"))

(import-unit P model:F)

(define main (proof-main P))
