# Terms for what holds of every set, for the lists of `by-list`, and for the forms of a body
(define-library (backend amd64-baseline proof every)
	(import (owl toplevel) (only (backend object proof tac) at) (only (bootstrap sx enc gen) sx-sym-ne) (only (bootstrap sx lib context) tr sym))
	(export inst list-at at-form)
	(begin
		# (A. y P y) /\ ws_isSet Y -> P Y, from the congruence CG of P
		(define (inst cg) `(!! opsUse c anr (mpbid (Lsyl ,cg anr) (Lsyl (!! get y (bi1d (Lsyl ,cg (bi2i mSetEq)))) (Lsyl anl anl)))))
		# in the step of `by-list`, D layers over G: the longer list is typed
		(define (list-at d) `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at d 1)) ,(at d 2)))
		# G -> what the inversion of a body's type says at the form C, from T: the body is typed, and H: its head is C
		(define (at-form c t h)
			(let ((arms (map (λ (d) (if (eq? c d) '(exp (Lsyl anr anr)) `(exp (sylc absurd (La1i ,(sx-sym-ne d c)) ,(tr (sym '(Lsyl anl anr)) `(Lsyl ,h anl))))))
							'(bLet bDo bBranch bJump bJumpInd bExit))))
				`(Lmpd (Lsyl sx_isBTermInv ,t) ,(fold (λ (acc a) `(eord ,acc ,a)) (car arms) (cdr arms)))))))
