# R1.1.1 (ELABORATOR.md E8.8, E8.9): its committed libraries (work/R1.1.1) on those of R0.2b and
# R0.2c: no frozen library. The verdict is mm0-c on the output against R1.1.1's own model.mm0,
# joined (r111/check.sh)
#   ya-lisp ya-elab/r111-model.scm check --out FILE.mmu

(import (core file) (core main) (prefix (only (R1.1.1 model) F) model:))

(define P (proof-file "../work/R1.1.1/model.mm0"))

(import-unit P model:F)

(define main (proof-main P))
