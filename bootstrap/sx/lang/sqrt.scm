# The pilot of SX: isqrt, structural on x/4, and the square root if there is one

(define-library (bootstrap sx lang sqrt)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat))
	(export sx-sqrt isqrt sqrt sqrt-or-zero)
	(begin
		(define-sx sx-sqrt (sx-nat)
			(define-type (Option t) (or ('Some t) 'None))
			(define-fn (isqrt (x Nat)) Nat
				(match x
					((or 'Z ('B1 'Z)) x)
					((or ('B0 ('B0 q)) ('B0 ('B1 q)) ('B1 ('B0 q)) ('B1 ('B1 q)))
						(let* ((r (nat-dbl (isqrt q))) (s (nat-inc r)))
							(if (nat-le (nat-mul s s) x) s r)))))
			(define-fn (sqrt (x Nat)) (Option Nat)
				(let ((y (isqrt x))) (if (nat-eq (nat-mul y y) x) `(Some ,y) 'None)))
			(define-fn (sqrt-or-zero (x Nat)) Nat
				(match (sqrt x)
					(('Some y) y)
					('None 0))))))
