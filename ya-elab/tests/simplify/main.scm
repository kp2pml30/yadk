(import (core file) (core main) (prefix (t consumer) consumer:))

(define P (proof-file "R0.2b/basis/set.mm0"))
(import-unit P consumer:F)
(define main (proof-main P))
