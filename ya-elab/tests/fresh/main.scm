(import (core file) (core main) (prefix (t fresh) fresh:))

(define P (proof-file "tests/steps/logic.mm0"))
(import-unit P fresh:F)
(define main (proof-main P))
