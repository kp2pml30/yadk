# An item has 1 cost at most, if the table has 1 row at most for each op
(define-library (backend baseline proof singly)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof terms) add-public)
		(prefix (only (backend baseline proof tolls) F) backend/baseline/proof/tolls:)
		(prefix (only (backend baseline proof onesum) F) backend/baseline/proof/onesum:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/singly"))
		(import-unit F backend/baseline/proof/tolls:F)
		(import-unit F backend/baseline/proof/onesum:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		# the part of what stands D facts before the last one
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define S 'xSetS)
		(define two `(xSetP ,S ,S))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (eals names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))
		(def F bld_single ((T class) (dummy i k w p q set)) wff #"A. i A. k A. w A. p A. q ((pr i (pr k w) e. T /\ pr i (pr p q) e. T) -> (k = p /\ w = q))")
		(theorem F bld_itemC ((A B V C class)) "A = B -> (pr A V e. C <-> pr B V e. C)" (proof (by congr)))
		(theorem F bld_totalC ((K W A B E class)) #"K = A /\ W = B -> pAdd K (pMul W E) = pAdd A (pMul B E)" (proof (by congr)))
		(define F (add-public F 'bld_costsOnce '((T class)) "bld_single T -> bli_once (bld_costs T)"
			# 1 fact is the 1st cost with its row, the last one the 2nd
			(let ((is `(xInjD ,S ,S (xSetP ,two ,two) blm_addSet ,(on 'anr 'anl))))
				(named `(!! iald f (!! iald v (!! iald w (exp
					(Lmpd (Lsyl (!! sx_abE z1 z2 (!! bld_costC i a e x k1 w1)) ,(on 'anr 'anl)) ,(elim '(i a e x k1 w1) `(exp
						(Lmpd (Lsyl (!! bld_costOut k2 w2 ,S ,S ,S ,S ,S) (mpbid (Lsyl bld_itemC ,(fst is)) ,(from 1 'anr 'anr))) ,(elim '(k2 w2) `(exp
							,(tr (snd `(xInjD ,S ,S (xSetP ,two ,two) blm_addSet ,(from 1 'anr 'anl)))
								`(Lsyl bld_totalC (Lmpd (iand ,(from 1 'anr 'anr 'anr) ,(on 'anr 'anr 'anr)) ,(eals '(i k1 w1 k2 w2) (from 3))))
								`(opsSym ,(on 'anr 'anl)))))))))))))))))
	))
