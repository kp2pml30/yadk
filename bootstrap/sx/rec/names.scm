# The names (bootstrap sx rec gen) makes for a function f: f<suffix>, and f_dec<i> per call site; checkers reserve them
(define-library (bootstrap sx rec names)
	(import (owl toplevel))
	(export rec-fn-suffixes rec-fn-suffix?)
	(begin
		(define rec-fn-suffixes
			'("_step" "_L" "_T" "_G" "_Lat" "_cong" "_Tat" "_loc" "_sets" "_small" "_hM" "_hyp" "_eqx" "_eqst" "_eq" "_set"
				"_stepSet" "Eq"))
		(define (rec-fn-suffix? s)
			(or (and (member s rec-fn-suffixes) #t)
				(let ((l (string->list s)))
					(and (> (length l) 4) (equal? (take l 4) (string->list "_dec")) (all (λ (c) (and (char>=? c #\0) (char<=? c #\9))) (drop l 4))))))))
