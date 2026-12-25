# As `put-names` of backend/object/proof/tac.scm, where the terms are sets only in the context, by the proofs in SPECS
(define-library (backend wasm proof file names)
	(import (owl toplevel)
		(only (backend object proof tac) up names-by))
	(export get-names get-more)
	(begin
		(define (get-more given specs body)
			(names-by (λ (s p) `(Lmpd ,(cadr s) (!! eximd ,(car s) (exp ,p)))) given
				(zip (λ (s i) (list (car s) (list 'Lsyl (cadr s) (up i)))) specs (iota 0 1 (length specs)))
				(λ (lf eq back) (body lf eq))))
		(define (get-names specs body) (get-more '() specs body))))
