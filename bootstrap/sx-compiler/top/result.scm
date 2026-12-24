# The result of a run by its head, for the theorems about the compilers
(define-library (bootstrap sx-compiler top result)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (bootstrap sx-compiler export yair) F) bootstrap/sx-compiler/export/yair:))
	(export F s tr sym refl mp* up at hd no other)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/result"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F bootstrap/sx-compiler/export/yair:F)
		(define (s . xs) (apply string-append xs))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym p) `(Lsyl Teqcom ,p))
		(define refl '(La1i mEqId))
		(define (mp* f . ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl f (car ps)) (cdr ps)))
		# hypothesis I of D in a context that nests to the left
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define hd '(La1i (ax_mp sx_headNode Teqcom)))
		# the goal from H, X = C .., and a proof that the head of X is D
		(define (no c d h p) `(sylc absurd (La1i ,(sx-sym-ne c d)) ,(tr hd (sym `(Lsyl sx_headEq ,h)) p)))
		(define (other c d) `(Lsyl (ax_mp ,(sx-sym-ne c d) absurd) (mEqTrd ,hd Lid)))

		(theorem F local sxce_someTy ((T X class)) #"sx_isOption T X -> sx_head X = sym_Some -> sx_arg1 X e. T"
			`(exp (Lmpd (Lsyl sx_isOptionInv anl) (eord (exp ,(no 'None 'Some 'anr '(Lsyl anr anl))) (exp (Lsyl anr anr))))))))
