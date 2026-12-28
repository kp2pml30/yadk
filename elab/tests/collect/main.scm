(import (core file) (core main) (prefix (t collect) collect:))

(define P (proof-file "logic/zf/set.mm0"))
(import-unit P collect:F)
(define main (proof-main P))
