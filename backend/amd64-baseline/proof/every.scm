# Terms for what holds of every set, and for the lists of `by-list`
(define-library (backend amd64-baseline proof every)
	(import (owl toplevel) (only (backend object proof tac) at))
	(export inst list-at)
	(begin
		# (A. y P y) /\ ws_isSet Y -> P Y, from the congruence CG of P
		(define (inst cg) `(!! opsUse c anr (mpbid (Lsyl ,cg anr) (Lsyl (!! get y (bi1d (Lsyl ,cg (bi2i mSetEq)))) (Lsyl anl anl)))))
		# in the step of `by-list`, D layers over G: the longer list is typed
		(define (list-at d) `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at d 1)) ,(at d 2)))))
