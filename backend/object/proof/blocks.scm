# The blocks of a program and of its lowered one, position by position
(define-library (backend object proof blocks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(prefix (only (backend object proof get) F) backend/object/proof/get:)
		(prefix (only (backend object proof jumpty) F) backend/object/proof/jumpty:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/blocks"))
		(import-unit F backend/object/proof/get:F)
		(import-unit F backend/object/proof/jumpty:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define cons-set '(La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))))

		(theorem F congr_yod_prog ((A1 B1 class)) #"A1 = B1 -> yod_prog A1 = yod_prog B1" 'sxb_spEq)
		(theorem F congr_sxd_prog ((A1 B1 class)) #"A1 = B1 -> sxd_prog A1 = sxd_prog B1" 'sxb_spEq)
		(theorem F congr_ol_blocks ((A1 B1 class)) #"A1 = B1 -> ol_blocks A1 = ol_blocks B1" 'ol_blocksEq)
		(theorem F congr_ol_fits_all ((A1 B1 class)) #"A1 = B1 -> ol_fits_all A1 = ol_fits_all B1" 'ol_fits_allEq)
		(theorem F congr_ol_params ((A1 A2 B1 B2 class)) #"A1 = B1 /\ A2 = B2 -> ol_params A1 A2 = ol_params B1 B2" '(sylc ol_paramsEq anl anr))
		(def F obl_blockOf ((S T class)) class #"pr (sxd_from1 (yod_ty S)) (yod_term T)")
		(def F obl_loweredOf ((S T class)) class #"pr (sxd_from1 (sxd_ty (obl_sig S))) (sxd_term (ol_term T (ol_params S (sx_B1 sx_Z))))")
		(def F obl_typedBlock ((S T class)) wff #"(sx_isList__OTy S /\ sx_isOTerm T) /\ ol_fits T = sx_True")
		(define F (congr-lemmas F '((obl_blockOf 2 #f) (obl_loweredOf 2 #f) (obl_typedBlock 2 #t))))
		(def F obl_matched ((X class) (dummy i w s t set)) wff
			#"A. i A. w (pr i w e. yod_prog X -> E. s E. t (obl_typedBlock s t /\ (w = obl_blockOf s t /\ pr i (obl_loweredOf s t) e. sxd_prog (ol_blocks X))))")
		(define F (congr-lemmas F '((obl_matched 1 #t))))
		(generate F (λ (env mutation)
			(let ((cons-of '(sx_Cons (sx_oBlock S T) R)))
				(map (λ (r) (equation env r))
					`((obq_blocksBlock (S T R) ((sx_isList (sxt_OBlock) ,cons-of)) (ol_blocks ,cons-of))
						(obq_fitsAllBlock (S T R) ((sx_isList (sxt_OBlock) ,cons-of)) (ol_fits_all ,cons-of)))))))

		(theorem F congr_sx_oBlock ((A1 A2 B1 B2 class)) #"A1 = B1 /\ A2 = B2 -> sx_oBlock A1 A2 = sx_oBlock B1 B2" '(sylc sx_oBlock_eq anl anr))
		(def F local obl_blockCase ((X class) (dummy s t set)) wff #"E. s E. t ((sx_isList__OTy s /\ sx_isOTerm t) /\ X = sx_oBlock s t)")
		(define F (congr-lemmas F '((obl_blockCase 1 #t))))
		(theorem F obl_blockIs ((a b set)) #"sx_isList sxt_OTy a /\ sx_isOTerm b -> obl_blockCase (sx_oBlock a b)"
			(put-names '() `((s1 ,V) (t1 ,V)) (λ (lf eq)
				`(iand ,(lf '(and (sx_isList__OTy s1) (sx_isOTerm t1)) '(iand (Lsyl sx_isList__OTyMem anl) anr)) ,(eq #f '(sx_oBlock s1 t1))))))
		(theorem F obl_blockForm ((X class) (bound s t set)) #"sx_isOBlock X -> E. s E. t ((sx_isList__OTy s /\ sx_isOTerm t) /\ X = sx_oBlock s t)"
			`(Lsyl (!! sx_abE u v congr_obl_blockCase) (!! sx_isOBlockInd a b
				(exp (sylc (!! sx_abI u v congr_obl_blockCase) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_oBlock_set))) obl_blockIs)))))

		(define lowered-set '(xSetP (ax_mp sxd_trSet sxd_from1Set) sxd_trSet))
		(theorem F obl_consUpC ((A M W class) (i y set) (hW #"xSet W")) #"y = ms i -> (pr y W e. sxd_cons A M <-> pr i W e. M)"
			(of-names '((w1 hW)) '(imp HERE (iff (wcel (pr y w1) MAP) (wcel (pr i w1) M))) 'obl_consUp))
		(theorem F obl_consAfter ((A M W class) (i set) (hW #"xSet W")) #"pr i W e. M -> pr (ms i) W e. sxd_cons A M"
			'(!! opsUse y1 (La1i obl_msSet) (sylc xElL (Lsyl xEq1 anr) (mpbird (Lsyl (obl_consUpC hW) anr) anl))))
		(theorem F obl_consZeroC((A M W class) (y set) (hW #"xSet W")) #"y = mz -> (pr y W e. sxd_cons A M <-> W = A)"
			(of-names '((w1 hW)) '(imp HERE (iff (wcel (pr y w1) MAP) (= w1 A))) 'obl_consZero))
		(theorem F obl_matchedNil ()#"obl_matched sx_Nil"
			(named `(ax_mp tru (!! iald i1 (!! iald w1 (exp (Lsyl xNone (iand (La1i yod_progNil) anr))))))))
		(theorem F obl_matchedCons ((s t l set))
			#"obl_typedBlock s t /\ (sx_isList sxt_OBlock l /\ obl_matched l) -> obl_matched (sx_Cons (sx_oBlock s t) l)"
			(let* ((s-ty (λ (g) `(Lsyl sx_isList__OTyInst ,(pth g 'anl 'anl 'anl)))) (t-ty (λ (g) (pth g 'anl 'anl 'anr))) (l-ty (λ (g) (pth g 'anr 'anl)))
					(block (λ (g) `(sylc sx_isOBlock_oBlock ,(s-ty g) ,(t-ty g))))
					(typed (λ (g) `(sylc sx_isList_Cons (Lsyl sx_isOBlock_el ,(block g)) ,(l-ty g))))
					(sig (λ (g) `(Lsyl sx_isList__BTyInst (sylc sx_isList__BTy_Cons (La1i obl_isTy64) (sylc sx_isList__BTy_Cons (La1i obl_isTy64)
						(Lsyl sx_isList__BTyMem (Lsyl ol_typesTy ,(s-ty g))))))))
					(body (λ (g) `(sylc ol_termTy ,(t-ty g) (sylc ol_paramsTy ,(s-ty g) (La1i (ax_mp sx_isNat_Z sx_isNat_B1))))))
					(source (λ (g) `(mEqTrd ,(mps 'yod_progCons (block g) (l-ty g)) (sylc sxd_consEq (La1i yod_blockBlock) ,same))))
					(target (λ (g) `(mEqTrd (Lsyl congr_sxd_prog (Lsyl obq_blocksBlock ,(typed g)))
						(mEqTrd ,(mps 'sxd_progCons `(sylc sx_isBBlock_bBlock ,(sig g) ,(body g)) `(Lsyl ol_blocksTy ,(l-ty g))) (sylc sxd_consEq (La1i sxd_blockBlock) ,same)))))
					(there (λ (g p) `(mpbird (Lsyl obl_elR ,(target g)) ,p))))
				`(!! iald i1 (!! iald w1 (exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j1)) (mpbid (Lsyl obl_elR ,(source 'anl)) anr)) (eord
					(exp ,(put-names '() `((s1 ,V) (t1 ,V)) (λ (lf eq)
						(lf '(and (obl_typedBlock s1 t1) (and (= w1 (obl_blockOf s1 t1)) (wcel (pr i1 (obl_loweredOf s1 t1)) R)))
							`(iand ,(pth (up 2) 'anl) (iand anrr ,(there (up 2) `(mpbird (Lsyl (obl_consZeroC ,lowered-set) anrl) ,same))))))))
					(!! opsElim j1 (exp (Lmpd (Lmpd anrr (Lsyl (!! eal w1) (Lsyl (!! eal j1) ,(pth (up 2) 'anr 'anr))))
						(!! eximd s1 (!! eximd t1 (exp (iand anrl (iand ,(pth 'anr 'anr 'anl) ,(there (up 3) `(mpbird (Lsyl (obl_consUpC ,lowered-set) ,(fst (at 3 2))) ,(pth 'anr 'anr 'anr))))))))))))))))))

		(def F local obl_matchedOf ((X class)) wff #"ol_fits_all X = sx_True -> obl_matched X")
		(define F (congr-lemmas F '((obl_matchedOf 1 #t))))
		(theorem F obl_matchedStep ((h l set) (bound s t set))
			#"(sx_isOBlock h /\ sx_isList sxt_OBlock l) /\ obl_matchedOf l -> obl_matchedOf (sx_Cons h l)"
			`(Lmpd (Lsyl (!! obl_blockForm s t) anll) (!! opsElim s (!! opsElim t (exp (mpbird (Lsyl congr_obl_matchedOf (sylc sx_Cons_eq anrr ,same))
				(exp (Lmpd (Lsyl obl_ifThen (mEqTrd (opsSym (Lsyl obq_fitsAllBlock (sylc sx_isList_Cons (Lsyl sx_isOBlock_el
						(sylc sx_isOBlock_oBlock (Lsyl sx_isList__OTyInst (Lsyl anl (Lsyl anl ,(at 2 1))))(Lsyl anr (Lsyl anl ,(at 2 1))))) ,(pth (up 2) 'anl 'anr)))) anr))
					(exp (Lsyl obl_matchedCons (iand (iand (Lsyl anl ,(at 3 1)) anrl)
						(iand ,(pth (up 3) 'anl 'anr) (Lmpd anrr ,(pth (up 3) 'anr))))))))))))))
		(theorem F pub obl_blocksMatched ((X class)) #"sx_isList sxt_OBlock X /\ ol_fits_all X = sx_True -> obl_matched X"
			`(Lmpd anr (Lsyl (Lsyl (!! sx_abE u v congr_obl_matchedOf) (!! sx_isListInd h l
				(ax_mp (ax_mp obl_matchedNil ax_1) (ax_mp sx_Nil_set (!! sx_abI u v congr_obl_matchedOf)))
				(exp (exp (sylc (!! sx_abI u v congr_obl_matchedOf) ,cons-set
					(Lsyl (!! obl_matchedStep s t) (iand (iand (Lsyl sx_isOBlock_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE u v congr_obl_matchedOf) (Lsyl sx_elOf anr)))))))))
				anl)))
		))
