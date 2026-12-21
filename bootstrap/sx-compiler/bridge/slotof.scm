# Frame slots: R3.1.3's `bk_slotOf` (a `pThe`) at its witness and past it, and the SX `c_bk_slotOf` under the
# instances of the homomorphisms of `nat_lt`, `nat_sub`, `nat_pred` it calls, as premises that carry their correctness
(define-library (bootstrap sx-compiler bridge slotof)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64 block sNode) bkA bkE bkS_nApp)
		(prefix (only (bootstrap sx-compiler bridge slots) F) bootstrap/sx-compiler/bridge/slots:)
		(prefix (only (bootstrap sx-compiler export bk layout) F) bootstrap/sx-compiler/export/bk/layout:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/slotof"))
		(import-unit F bootstrap/sx-compiler/bridge/slots:F)
		(import-unit F bootstrap/sx-compiler/export/bk/layout:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(theorem F sxbs_theEmpty ((bound n y set) (P (wff n)) (Q (wff y)) (hs #"n =s y -> (P <-> Q)"))
			#"A. y (finiteNat y -> ~ Q) -> pThe (pAb n P) = mz"
			'(Lsyl (!! pThe0 aux1) @ Lsyl notnot1 @ alimi @ exp @ mtand (Lmpd anr anl) @ mpbid
				(Lsyl (syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin hs)) bian1) (Lsyl anr anl)) @ mpbird
				(sylc bPEval anr (Lsyl anr anl)) (mpbird (Lsyl bSingleAt (Lsyl anr anl)) (La1i mEqId))))
		(define slot-hs '(!! exeqd n (aneq2d (aneq2d (Lsyl Teqeq1 (Lsyl Taddeq1 (Lsyl Taddeq1 (bi2i mSetEq))))))))
		(theorem F pub sxbs_slotOfV ((N I S class))
			#"pNat I -> pNat S -> pAdd (pAdd S I) u1 = N -> bk_slotOf N (bk_num I) = S"
			(mm1-proof
				(let* ((nI (bkA 3 1)) (nS (bkA 3 2)) (eq (bkA 3 3))
						(G2 (λ (p) `(Lsyl ,p anll)))
						(G4 (λ (p) `(Lsyl ,p (Lsyl anl (Lsyl anl (Lsyl anl anr))))))
						(NI `(bkS_Tsyl3 bkS_numInj (Lsyl indNatCv (Lsyl anl anr)) ,(G2 nI) (opsSym (Lsyl anl (Lsyl anr anr)))))
						(NIe '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr (Lsyl anr anr))))
						(YI `(mEqTrd (Lsyl Taddeq1 (Taddeq2d (opsSym ,NI))) (mEqTrd (Lsyl anr (Lsyl anr anr)) (opsSym ,(G2 eq))))))
					(with-dummies (aux1)
						(bkE 3
							`(sylc (bkS_Tthe ,slot-hs) ,nS
								(!! iald y (exp (ibid
									(Lcom12 (!! eex n (Lcom12 (exp ,(bkS_nApp 'bkS_ncan (list '(Lsyl indNatCv anlr) (G2 nS) (G2 nI) YI))))))
									(exp (!! opsUseNat i (Lsyl ,nI anll) (!! put n (exp (iand (mpbird (Lsyl bFin anl) (Lsyl anl (Lsyl anr anr)))
										(iand (opsSym (Lsyl bkS_NnumCong ,NIe))
											(mEqTrd (Lsyl Taddeq1 (Taddeqd (Lsyl anr (Lsyl anl anr)) ,NIe)) ,(G4 eq)))))))))))))))))
		# `pAdd (pAdd A B) u1 = ms (pAdd A B)`
		(define (add1 pab) `(mEqTrd (Taddeq2d Db10) (Dadd12 ,pab)))
		(theorem F pub sxbs_slotOf0 ((N I class))
			#"pNat I -> ~ paLT I N -> bk_slotOf N (bk_num I) = mz"
			(lets ((nI '(Lsyl anl (Lsyl anl anl))) (fy '(Lsyl anr anl)) (fn '(Lsyl anl anr))
					(eqnum '(Lsyl anl (Lsyl anr anr))) (eqsum '(Lsyl anr (Lsyl anr anr)))
					(py `(Lsyl indNatCv ,fy)) (pn `(Lsyl indNatCv ,fn))
					(nIe `(bkS_Tsyl3 bkS_numInj ,pn ,nI (opsSym ,eqnum)))
					(eqN `(mEqTrd (Tsuceqd (Daddcom ,pn ,py)) (mEqTrd (opsSym ,(add1 `(sylc pAddNat ,py ,pn))) ,eqsum)))
					(ltn `(mpbid (Lsyl ordLtCongR ,eqN)
						(bkS_Tsyl3 bkL_leLt ,pn (sylc bkL_addLe ,pn ,py) (Lsyl ordLtSuccSelf (sylc pAddNat ,pn ,py)))))
					(lt `(mpbid (Lsyl word_ltCongL ,nIe) ,ltn)))
				`(exp @ Lsyl (!! sxbs_theEmpty s y ,slot-hs) @ !! iald y @ exp @ !! nexd n @ mtd (Lsyl anr anl) (exp ,lt))))
		(theorem F pub sxbs_slotOf ((N X class))
			#"sx_isNat N -> sx_isNat X -> (nat_lt X N = sx_True <-> paLT (natv X) (natv N)) -> (~ paLT (natv N) (natv X) -> pAdd (natv (nat_sub N X)) (natv X) = natv N) -> (~ natv (nat_sub N X) = mz -> ms (natv (nat_pred (nat_sub N X))) = natv (nat_sub N X)) -> bk_slotOf (natv N) (bk_num (natv X)) = natv (c_bk_slotOf N X)"
			(lets ((h (λ (i) `(Lsyl ,(bkA 5 i) anl)))
					(px `(Lsyl natvNat ,(h 2)))
					(psub `(sylc nat_subTy ,(h 1) ,(h 2)))
					(ps `(Lsyl natvNat (Lsyl nat_predTy ,psub)))
					(nlt `(sylc ws_ltAsym ,px anr))
					(eqd `(Lmpd ,nlt ,(h 4)))
					(xn `(mEqTrd (opsSym (Dadd01 (Lsyl ,px anl))) (mEqTrd (Lsyl Taddeq1 (opsSym anr)) (Lsyl ,eqd anl))))
					(dnz `(mtd (Lsyl ordIrrefl ,px) (exp (mpbid (Lsyl ordLtCongR (opsSym ,xn)) (Lsyl anr anl)))))
					(eqp `(Lmpd ,dnz ,(h 5)))
					(eqs `(mEqTrd ,(add1 `(sylc pAddNat ,ps ,px))
						(mEqTrd (opsSym (DaddS1 ,ps ,px)) (mEqTrd (Lsyl Taddeq1 ,eqp) ,eqd))))
					(yes `(mEqTrd (sxn_syl3 sxbs_slotOfV ,px ,ps ,eqs)
						(opsSym (Lsyl natvEq (Lsyl ws_ifT (mpbird ,(h 3) anr))))))
					(no `(mEqTrd (sylc sxbs_slotOf0 ,px anr)
						(opsSym (mEqTrd (Lsyl natvEq (Lsyl ws_ifF (mtbird ,(h 3) anr))) (La1i natv_Z))))))
				(bkE 5 `(casesd (exp ,yes) (exp ,no)))))
		(theorem F pub sxbs_slotOfN ((N X class))
			#"sx_isNat N -> sx_isNat X -> bk_slotOf (natv N) (bk_num (natv X)) = natv (c_bk_slotOf N X)"
			(lets ((sub (λ (n x) `(sylc nat_subTy ,n ,x)))
					(lt '(sylc sxa_ltV anr anl))
					(ge `(exp (mEqTrd (Daddcom (Lsyl natvNat ,(sub '(Lsyl anl anl) '(Lsyl anr anl))) (Lsyl natvNat (Lsyl anr anl)))
						(Lmpd anr (sylc sxa_subV (Lsyl anl anl) (Lsyl anr anl))))))
					(nz `(mtd anr (exp (mEqTrd (Lsyl natvEq anr) (La1i natv_Z)))))
					(pr `(exp (sylc sxa_predV ,(sub '(Lsyl anl anl) '(Lsyl anr anl)) ,nz))))
				(bkE 2 (fold (λ (acc p) `(Lmpd ,p ,acc)) '(La1i sxbs_slotOf) (list 'anl 'anr lt ge pr)))))))
