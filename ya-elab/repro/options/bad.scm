(import (core file) (prefix (only (t w) F) w:))
(define P (proof-file "bad.mm0"))
(import-unit P w:F)
(define main (proof-main P))
