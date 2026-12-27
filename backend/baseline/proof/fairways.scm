# Each way of the loop through a body up to the start of a 2nd arm is among those of `blp_arms`, whatever stands in front of the lists
(define-library (backend baseline proof fairways)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend baseline proof terms) str)
		(prefix (only (backend baseline proof bothways) F) backend/baseline/proof/bothways:)
		(prefix (only (backend baseline proof armslo) F) backend/baseline/proof/armslo:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/fairways"))
		(import-unit F backend/baseline/proof/bothways:F)
		(import-unit F backend/baseline/proof/armslo:F)
		(define V 'xSetS)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define ways (str #"A. u A. v A. r A. f A. s A. n (((blt_passed Rr blt_weights (blp_tops blt_weights) n r (pr f s) /\ blt_awaits blt_weights (pr f s) n) /\ "
			#"((r e. (blp_tops blt_weights) /\ ~ n = mz) /\ ~ blt_opens f)) -> pr (pr u r) (pr v (pr f s)) e. blp_arms)"))
		(define awaited (on 'anr 'anl 'anr))
		(theorem F blp_fairsWays ((Rr class) (bound u v r f s n set)) (str "blp_fairs Rr -> " ways)
			(named `(!! iald u (!! iald v (!! iald r (!! iald f (!! iald s (!! iald n (exp
				(Lsyl (blp_armsPair ,V ,V ,V (xSetP ,V ,V)) (Lsyl (blp_fairsPassed ,V ,V ,V ,V)
					(iand (iand anl (iand (iand (Lsyl (blt_awaitsNat (xSetP ,V ,V) ,V) ,awaited) ,awaited) (iand ,(on 'anr 'anr 'anl 'anr) ,(on 'anr 'anr 'anr))))
						,(on 'anr 'anl 'anl)))))))))))))
	))
