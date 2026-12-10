# R1.1.1 (ELABORATOR.md E8.8, E8.9): its .mm1 files transpiled by tools/mm1-transpile into r111/, on
# the R0.2b and R0.2c files it imports, transpiled into base/: no frozen library. The verdict is
# mm0-c on the output against R1.1.1's own model.mm0, joined (r111/check.sh)
#   ya-lisp ya-elab/r111-model.scm check --out FILE.mmu

(import (core file) (prefix (only (r111 model) F) model:))

(define P (proof-file "../work/R1.1.1/model.mm0"))

(import-unit P model:F)

(define main (proof-main P))
