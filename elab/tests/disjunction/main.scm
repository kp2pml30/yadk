(import (core file) (core main) (prefix (t disjunction) disjunction:))

(define P (proof-file "logic/zf/set.mm0"))
(import-unit P disjunction:F)
(define main (proof-main P))
