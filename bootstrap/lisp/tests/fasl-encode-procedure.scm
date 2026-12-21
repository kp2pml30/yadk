(import (only (ya fasl) fasl-encode))
(fasl-encode (cons 1 (list (λ (x) (+ x seed)))))
