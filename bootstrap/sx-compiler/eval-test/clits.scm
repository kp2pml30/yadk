# Goals of the bench units over track E's compiler base: list_take_pad Nil 2^K Z, 2^K Z
(define-library (bootstrap sx-compiler eval-test clits)
	(import (owl toplevel) (only (bootstrap sx eval eval) sx-eval-goals) (only (bootstrap sx-compiler eval-test cc lits) cc-options) (only (bootstrap sx-compiler src base) sx-cc-base))
	(export pad-decls)
	(begin
		(define (nest h n leaf) (if (= n 0) leaf (list h (nest h (- n 1) leaf))))
		(define (zeros n) (if (= n 0) '(sx_Nil) (list 'sx_Cons '(sx_Z) (zeros (- n 1)))))
		(define (pad-decls env k)
			(sx-eval-goals env 'evd
				(list (list (string->symbol (string-append "pad" (number->string k 10)))
					(list 'list_take_pad '(sx_Nil) (nest 'sx_B0 k '(sx_B1 (sx_Z))) '(sx_Z))
					(zeros (expt 2 k))))
				(cc-options env '("") (list sx-cc-base))))))
