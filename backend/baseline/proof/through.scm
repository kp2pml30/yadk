# Between 2 cursors in a body of the Lisp all items go through: for 1 record, and for each op with its records
(define-library (backend baseline proof through)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs open)
		(backend object proof tac)
		(only (backend baseline proof made) on from same sym with text)
		(only (backend baseline proof quiets) is-set)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof coursesteps) number-term)
		(only (backend baseline proof changes) change-name)
		(prefix (only (backend baseline proof changes) F) backend/baseline/proof/changes:)
		(prefix (only (backend baseline proof numbering) F) backend/baseline/proof/numbering:))
	(export F parts code-stage)
	(begin
		(define F (unit "backend/baseline/proof/through"))
		(import-unit F backend/baseline/proof/changes:F)
		(import-unit F backend/baseline/proof/numbering:F)
		(define (str . parts) (flat (foldr string-append "" parts)))
		(define S 'xSetS)
		(define none (num 0))

		# --What is given: the lists of the items, N blocks in the header, more than the runtime has, their numbers C, and the slots L
		(def F pub blj_given ((O Ne Fs N W C L S class)) wff #"(blp_nexts O Ne Fs /\ (pNat N /\ paLT lz_runtimeBlocks N)) /\ (blv_numbers W C N /\ blv_row L mz S)")
		(theorem F blj_givenNexts ((O Ne Fs N W C L S class)) "blj_given O Ne Fs N W C L S -> blp_nexts O Ne Fs" (named '(Lsyl anl anl)))
		(theorem F blj_givenBlocks ((O Ne Fs N W C L S class)) #"blj_given O Ne Fs N W C L S -> pNat N /\ paLT lz_runtimeBlocks N" (named '(Lsyl anr anl)))
		(theorem F blj_numberC ((C N class) (b a q set)) #"q = a -> ((pr b q e. C -> paLT q N) <-> (pr b a e. C -> paLT a N))" (proof (by congr)))
		(theorem F blj_numberAt ((W C N class) (b q set)) #"blv_numbers W C N -> pr b q e. C -> paLT q N"
			(named '(exp (Lsyl anr (mpbid (Lsyl (Lsyl (!! eal q) (Lsyl anr anr)) anl) (Lsyl (!! iex b) anr))))))
		(theorem F blj_numberBelow ((O Ne Fs N W C L S class) (b a set)) #"blj_given O Ne Fs N W C L S /\ pr b a e. C -> pNat a /\ paLT a N"
			`(Lmpd (sylc (!! blj_numberAt b a) ,(on 'anl) anr) (exp (iand (Lsyl ble_underNat (iand (Lsyl anl (Lsyl blj_givenBlocks ,(from 1 'anl))) anr)) anr))))

		# --Rows
		(theorem F blj_rowInC ((R E X Y class) (w set) (bound j set)) #"X = Y -> ((pr X w e. R -> E. j (paLT j E /\ X = pAdd mz j)) <-> (pr Y w e. R -> E. j (paLT j E /\ Y = pAdd mz j)))" (proof (by congr)))
		(theorem F blj_rowAll ((R E class) (i w set) (bound j set)) #"blv_row R mz E -> pr i w e. R -> E. j (paLT j E /\ i = pAdd mz j)" (named '(Lsyl (Lsyl (!! eal w) (!! eal i)) anl)))
		(theorem F blj_rowIn ((R E X class) (w set) (bound j set) (hX "xSet X")) #"blv_row R mz E /\ pr X w e. R -> E. j (paLT j E /\ X = pAdd mz j)"
			(named '(imp (!! opsUse i (La1i hX) (mpbid (Lsyl (!! blj_rowInC j) anr) (Lsyl (!! blj_rowAll i j) anl))))))
		(theorem F blj_memberC ((K R class) (w t set)) "w = t -> (pr K w e. R <-> pr K t e. R)" (proof (by congr)))
		(theorem F blj_onlyOne ((K R class) (t set) (bound w set)) "A. w (pr K w e. R <-> w = t) -> pr K t e. R"
			(named `(!! opsUse w (La1i ,S) (mpbid (Lsyl blj_memberC anr) (mpbird (Lsyl (!! eal w) anl) anr)))))
		(theorem F blj_rowHas ((R E class) (k set) (bound t set)) #"blv_row R mz E /\ paLT k E -> E. t pr (pAdd mz k) t e. R"
			(named '(Lsyl (!! eximi t (!! blj_onlyOne w1)) (imp (Lsyl (!! eal k) anr)))))
		(theorem F blj_zeroSum ((j x class)) #"pNat j /\ x = pAdd mz j -> x = j" (proof (by lia :cert ((0 1)))))
		(theorem F blj_lessC ((X Y Z class)) "X = Y -> (paLT X Z <-> paLT Y Z)" (proof (by congr)))
		# a number that the row has is below its length
		(theorem F blj_rowBelow ((R E X class) (w set) (hX "xSet X")) #"(blv_row R mz E /\ pNat E) /\ pr X w e. R -> pNat X /\ paLT X E"
			(named (with 'j `(Lsyl (!! blj_rowIn j hX) (iand ,(on 'anl 'anl) anr))
				`(Lmpd (Lsyl ble_underNat (iand ,(from 1 'anl 'anr) ,(on 'anr 'anl))) (exp (Lmpd (Lsyl blj_zeroSum (iand anr ,(from 1 'anr 'anr))) (exp (iand
					(mpbird (Lsyl bNatCong anr) ,(from 1 'anr)) (mpbird (Lsyl blj_lessC anr) ,(from 2 'anr 'anl))))))))))
		(theorem F blj_rowNotLess ((R class) (m k set)) #"((blv_row R mz m /\ pNat m) /\ blv_row R mz k) /\ paLT m k -> ~ mz = mz"
			(named (with 't `(Lsyl (!! blj_rowHas t) (iand ,(on 'anl 'anr) anr))
				`(sylc absurd (Lsyl ordIrrefl ,(from 1 'anl 'anl 'anr)) (mpbid (Lsyl blj_lessC (Lsyl opsSym (Lsyl blj_zeroSum (iand (Lsyl anl (Lsyl (blj_rowBelow blm_addSet) (iand ,(from 1 'anl 'anl) anr))) ,same))))
					(Lsyl anr (Lsyl (blj_rowBelow blm_addSet) (iand ,(from 1 'anl 'anl) anr))))))))
		(theorem F blj_notLess ((a b wff)) #"(a /\ b -> ~ mz = mz) -> a -> ~ b" '(exp (exp (mtd (La1i mEqId) (exp (imp (Lsyl (exp Lid) (Lsyl anl anl))))))))
	))
