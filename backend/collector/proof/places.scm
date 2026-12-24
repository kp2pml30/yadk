# Where the words of a list of values are: `any`s at one place, all else at another
(define-library (backend collector proof places)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof casts) F) backend/collector/proof/casts:)
		(prefix (only (backend collector proof export lower) F) backend/collector/proof/export/lower:)
		(prefix (only (backend object proof low) F) backend/object/proof/low:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/places"))
		(import-unit F backend/collector/proof/casts:F)
		(import-unit F backend/collector/proof/export/lower:F)
		(import-unit F backend/object/proof/low:F)
		(def F cgr_isAny ((dummy t set)) class #"{t | t = yo_any}")
		(def F cgr_notAny ((dummy t set)) class #"{t | ~ t = yo_any}")
		(def F cgr_rank ((Q T F class) (dummy j t x set)) wff
			#"abp_ybMap F /\ A. j A. t A. x ((pr j t e. T /\ pr j x e. F) -> pr (ms j) (ws_if (t e. Q) (ms x) x) e. F)")
		(def F cgr_values ((P L T H class) (dummy j t u v w n s k set)) wff
			#"(abp_ybMap H /\ (A. j A. t (pr j t e. T -> E. u E. w (pr j (pr u w) e. H /\ obl_low t u)) /\ A. j A. v (pr j v e. H -> E. t pr j t e. T))) /\ A. j A. u A. w (pr j (pr u w) e. H -> yb_bits u40 w /\ (A. n (u = yb_bv n -> yb_bits n w) /\ A. s (u = yb_code s -> E. k yb_blockAt P L s w k)))")
		(def F cgr_filed ((U X Q T F H class) (dummy j t x u w set)) wff
			#"A. j A. t A. x A. u A. w ((pr j t e. T /\ t e. Q) /\ (pr j x e. F /\ pr j (pr u w) e. H) -> mem_raw_loadRel U (pAdd X (pMul u8 x)) u8 w)")
		(def F cgr_spots ((X F class) (dummy j x set)) wff #"pNat X /\ A. j A. x (pr j x e. F -> pNat x /\ yb_bits u40 (pAdd X (pMul u8 x)))")
		(def F cgr_tail ((S T D class) (dummy j t set)) wff #"A. j A. t (pNat j -> (pr j t e. S <-> pr (pAdd D j) t e. T))")

		(theorem F cgr_anyI ((T class) (hT #"xSet T")) #"T = yo_any -> T e. cgr_isAny" (named '(sylc (!! sx_abI u v Teqeq1) (La1i hT) Lid)))
		(theorem F cgr_anyE ((T class)) #"T e. cgr_isAny -> T = yo_any" (named '(!! sx_abE u v Teqeq1)))
		(theorem F cgr_notI ((T class) (hT #"xSet T")) #"~ T = yo_any -> T e. cgr_notAny" (named '(sylc (!! sx_abI u v (noteqd Teqeq1)) (La1i hT) Lid)))
		(theorem F cgr_notE ((T class)) #"T e. cgr_notAny -> ~ T = yo_any" (named '(!! sx_abE u v (noteqd Teqeq1))))

		# --The rest of a list
		(theorem F pub cgr_tailAll ((T class)) #"cgr_tail T T mz"
			(named (list 'ax_mp 'tru (all '(j t) '(exp (Lsyl obl_elL (sylc xPairEq (opsSym (Dadd01 anr)) (La1i mEqId))))))))
		(theorem F cgr_tailAt ((S T D class) (bound j t set))#"cgr_tail S T D /\ pNat j -> (pr j t e. S <-> pr (pAdd D j) t e. T)" (named `(imp ,(inst '(j t)))))
		(theorem F cgr_tailAtC ((S T D J W class) (hJ #"xSet J") (hW #"xSet W")) #"cgr_tail S T D /\ pNat J -> (pr J W e. S <-> pr (pAdd D J) W e. T)"
			(of-names '((j hJ) (t hW)) '(imp (and (cgr_tail S T D) (pNat j)) (iff (wcel (pr j t) S) (wcel (pr (pAdd D j) t) T))) '(!! cgr_tailAt j t)))
		(theorem F pub cgr_tailEnd ((T class) (d j t set) (bound i set)) #"(cgr_tail mz T d /\ pNat d) /\ (pNat j /\ pr j t e. T) -> paLT j d"
			`(casesd (exp anr) (exp (Lmpd ,(mps '(!! abp_cmpGe i) (pth 'anl 'anr 'anl) (pth 'anl 'anl 'anr) 'anr) (!! opsElim i (exp (Lsyl obl_inNone
				(mpbird (Lsyl (cgr_tailAtC ,V ,V) (iand ,(pth 'anl 'anl 'anl 'anl) (Lsyl indNatCv anrl)))
					(sylc xElL (sylc xPairEq (opsSym anrr) ,same) ,(pth 'anl 'anl 'anr 'anr))))))))))
		(theorem F cgr_tailSum ((D J class)) #"pNat D /\ pNat J -> pAdd D (ms J) = pAdd (ms D) J" (proof (by lia)))
		(theorem F cgr_consMs ((A M W class) (i set) (bound y set) (hW #"xSet W")) #"T. -> (pr (ms i) W e. sxd_cons A M <-> pr i W e. M)"
			`(!! opsUse y (La1i obl_msSet) (bitrd (Lsyl obl_elL (sylc xPairEq (opsSym anr) ,same)) (Lsyl (obl_consUpC hW) anr))))
		(theorem F pub cgr_tailCons ((V M T class) (d set) (bound j t y set) (hV #"xSet V"))
			#"cgr_tail (sxd_cons V M) T d /\ pNat d -> pr d V e. T /\ cgr_tail M T (ms d)"
			`(iand (sylc xElL (sylc xPairEq (Dadd02 anr) ,same)
					(mpbid (Lsyl (cgr_tailAtC ,(num 0) hV) (iand anl (La1i pZeroNat))) (La1i (cgr_first hV))))
				,(all '(j t) `(exp (bitrd (Lsyl bicom (La1i (ax_mp tru (!! cgr_consMs y ,V))))
					(bitrd (Lsyl (cgr_tailAtC obl_msSet ,V) (iand anll (Lsyl pSuccNat anr))) (Lsyl obl_elL (sylc xPairEq (Lsyl cgr_tailSum (iand anlr anr)) ,same))))))))

		# --The places
		(define (rank-at new) `(exp (sylc xElL (sylc xPairEq ,same ,new) (Lmpd anrl (Lsyl ,(inst '(j t x)) (Lsyl anr anl))))))
		(theorem F pub cgr_rankIn ((Q T F class) (bound j t x set)) #"cgr_rank Q T F -> (pr j t e. T /\ pr j x e. F) /\ t e. Q -> pr (ms j) (ms x) e. F" (named (rank-at '(Lsyl ws_ifT anrr))))
		(theorem F pub cgr_rankOut ((Q T F class) (bound j t x set)) #"cgr_rank Q T F -> (pr j t e. T /\ pr j x e. F) /\ ~ t e. Q -> pr (ms j) x e. F" (named (rank-at '(Lsyl ws_ifF anrr))))
		))
