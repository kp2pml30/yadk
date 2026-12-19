# Goals of the bench units over track E's pilot: isqrt (2^K - 1) = 2^(K/2) - 1, K even
(define-library (SX eval bench plits)
	(import (owl toplevel) (only (SX eval eval) sx-eval-goals) (only (SX eval tests pilot) pilot-options))
	(export isqrt-decls)
	(begin
		(define (ones k) (if (= k 0) '(sx_Z) (list 'sx_B1 (ones (- k 1)))))
		(define (isqrt-decls env k)
			(sx-eval-goals env 'evq
				(list (list (string->symbol (string-append "isqrt" (number->string k 10))) (list 'isqrt (ones k)) (ones (quotient k 2))))
				pilot-options))))
