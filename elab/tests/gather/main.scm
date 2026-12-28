(import (core file) (core main) (prefix (t gather) gather:))

(define P (proof-file "logic/zf/set.mm0"))
(import-unit P gather:F)
(define main (proof-main P))
