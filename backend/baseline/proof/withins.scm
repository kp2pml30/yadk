# Pairs `Rr` that are each one of rank 1 or of rank 2, as those of a program are
(define-library (backend baseline proof withins)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (backend baseline proof fairobjects) F) backend/baseline/proof/fairobjects:)
		(prefix (only (backend baseline proof fairlisp) F) backend/baseline/proof/fairlisp:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/withins"))
		(import-unit F backend/baseline/proof/fairobjects:F)
		(import-unit F backend/baseline/proof/fairlisp:F)
		(define (str . parts) (foldr string-append "" parts))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define V 'xSetS)
		(define (row w) (str "(" w #" e. Rr -> (" w #" e. blr_objectPairs Es \/ " w " e. blr_lispPairs Es K))"))
		(def F pub bli_within ((Rr Es K class) (dummy w set)) wff (str "A. w " (row "w")))
		(theorem F bli_withinAll ((Rr Es K class) (bound w set)) (str "bli_within Rr Es K -> A. w " (row "w")) (named 'Lid))
		(theorem F bli_withinC ((Rr Es K W class) (w set)) (str "w = W -> (" (row "w") " <-> " (row "W") ")") (proof (by congr)))
		(theorem F bli_withinIs ((Rr Es K W class) (bound w set) (hW "xSet W")) (str "bli_within Rr Es K -> " (row "W"))
			(named '(!! opsUse w (La1i hW) (mpbid (Lsyl bli_withinC anr) (Lsyl (!! eal w) (Lsyl (!! bli_withinAll w) anl))))))
		(theorem F pub bli_withinAt ((Rr Es K W class) (hW "xSet W")) #"bli_within Rr Es K /\ W e. Rr -> W e. blr_objectPairs Es \/ W e. blr_lispPairs Es K"
			(named '(Lmpd anr (Lsyl (!! bli_withinIs w hW) anl))))

		# --So all of them are fair
		(define pair "pr (pr h (pr f r)) (pr k c)")
		(theorem F bli_fairAt ((Rr class) (bound h f r k c set)) (str "blp_fairs Rr -> " pair " e. Rr -> blp_fair f r c")
			(named (foldr (λ (x p) `(Lsyl (!! eal ,x) ,p)) 'Lid '(c k r f h))))
		(define (fair-by all) `(exp (Lmpd anr (La1i (ax_mp ,all (!! bli_fairAt h f r k c))))))
		(theorem F pub bli_withinFair ((Rr Es K class)) "bli_within Rr Es K -> blp_fairs Rr"
			(named `(Lsyl (!! bpf_fairsMade h f r k c) ,(foldr (λ (x p) `(!! iald ,x ,p)) `(exp (Lmpd (bli_withinAt (xSetP (xSetP ,V (xSetP ,V ,V)) (xSetP ,V ,V)))
				(eord ,(fair-by 'blr_objectPairsFair) ,(fair-by 'blr_lispPairsFair)))) '(h f r k c)))))
	))
