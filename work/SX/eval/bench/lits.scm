# Goals of the bench units: nat_inc on 2^K - 1, the longest carry chain of K bits; nat_dbl on K B1-nodes
(define-library (SX eval bench lits)
	(import (owl toplevel) (only (SX eval eval) sx-eval-goals))
	(export inc-decls dbl-decls)
	(begin
		(define (ones k) (if (= k 0) '(sx_Z) (list 'sx_B1 (ones (- k 1)))))
		(define (pow k) (if (= k 0) '(sx_B1 (sx_Z)) (list 'sx_B0 (pow (- k 1)))))
		(define (name s k) (string->symbol (string-append s (number->string k 10))))
		(define (inc-decls env k)
			(sx-eval-goals env 'evi (list (list (name "inc" k) (list 'nat_inc (ones k)) (pow k)))
				'((intros sx_isNat_Z sx_isNat_B0 sx_isNat_B1))))
		# nat_dbl on a literal of k B1-nodes
		(define (dbl-decls env k)
			(sx-eval-goals env 'evd (list (list (name "dbl" k) (list 'nat_dbl (ones k)) (list 'sx_B0 (ones k))))))))
