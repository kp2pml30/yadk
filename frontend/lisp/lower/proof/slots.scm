# What the first names of a block are, 1 lemma for each place: `enter` for blocks with many arguments
(define-library (frontend lisp lower proof slots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx baseline proof exec) enter)
		(prefix (only (frontend sx baseline proof exec) F) frontend/sx/baseline/proof/exec:))
	(export F entered)
	(begin
		(define F (unit "frontend/lisp/lower/proof/slots"))
		(import-unit F frontend/sx/baseline/proof/exec:F)
		(define (name i) (string->symbol (str "lzPlaceIs" i)))
		(define (class i) (string->symbol (str "A" i)))
		(define F
			(fold
				(λ (u i)
					(let* ((classes (map class (iota 1 1 (+ i 1)))) (vals (map (λ (_) '(#f . Lid)) classes)))
						(put u 'decls (cons (list 'theorem (name i) 'local
								(assert-text "theorem" (name i) (list (append classes '(T R class)))
									(let ((last (str "(pr T A" i ")")))
										(str "xSet A" i " -> skv_is (sxd_from1 " (foldr (λ (a r) (str "(sxd_cons " (if (eq? a (class i)) last a) " " r ")")) "R" classes) ") "
											(number-text i) " " last)))
								(let ((row (list-ref (enter vals) (- i 1)))) (list (cadr row))))
							(get u 'decls '())))))
				F (iota 1 1 19)))
		# the rows for the arguments with the pairs VALS of types and proofs that they are sets
		(define (entered vals) (zip (λ (v i) (list i `(Lsyl ,(name i) ,(cdr v)) #f)) vals (iota 1 1 (+ 1 (length vals)))))
))
