(import (core file) (core main) (prefix (t consumer) consumer:))

(define P (proof-file "logic/zf/set.mm0"))
(import-unit P consumer:F)
(define main (proof-main P))
