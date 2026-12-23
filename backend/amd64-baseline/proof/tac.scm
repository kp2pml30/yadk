# Terms for proofs by induction over a list
(define-library (backend amd64-baseline proof tac)
	(import (owl toplevel) (only (backend object proof tac) at))
	(export by-list ih)
	(begin
		# G -> sx_isList T M -> P M, from the congruence CG of P, BASE: P sx_Nil, and STEP: P (sx_Cons x l) in the context
		# ((G /\ x ec. T) /\ sx_isList T l) /\ the hypothesis at l
		(define (by-list cg base step)
			`(syl6 (!! sx_abE v w ,cg) (!! rec_listIndG x l (La1i (ax_mp ,base (ax_mp sx_Nil_set (!! sx_abI v w ,cg))))
				(exp (exp (exp (sylc (!! sx_abI v w ,cg) (Lsyl sx_indSet (sylc sx_isList_Cons (Lsyl sx_elOf ,(at 3 1)) ,(at 3 2))) ,step)))))))
		# the hypothesis, K layers over G
		(define (ih cg k) `(Lsyl (!! sx_abE v w ,cg) (Lsyl sx_elOf ,(at k 3))))))
