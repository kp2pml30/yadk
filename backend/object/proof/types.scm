# The decoder of types gives different types for different syntax
(define-library (backend object proof types)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof maps) F) backend/object/proof/maps:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/types"))
		(import-unit F backend/object/proof/maps:F)

		(theorem F congr_yod_ty ((A1 B1 class)) #"A1 = B1 -> yod_ty A1 = yod_ty B1" 'sxb_trEq)
		(theorem F congr_sx_isNat ((A1 B1 class)) #"A1 = B1 -> (sx_isNat A1 <-> sx_isNat B1)" 'sx_indCong)
		(theorem F congr_sx_isOTy ((A1 B1 class)) #"A1 = B1 -> (sx_isOTy A1 <-> sx_isOTy B1)" 'sx_isOTyCong)
		(theorem F congr_sx_isList__OTy ((A1 B1 class)) #"A1 = B1 -> (sx_isList__OTy A1 <-> sx_isList__OTy B1)" 'sx_isList__OTyCong)
		(theorem F congr_sx_oBv ((A1 B1 class)) #"A1 = B1 -> sx_oBv A1 = sx_oBv B1" 'sx_oBv_eq)
		(theorem F congr_sx_oCodeOf ((A1 B1 class)) #"A1 = B1 -> sx_oCodeOf A1 = sx_oCodeOf B1" 'sx_oCodeOf_eq)
		(theorem F congr_sx_Cons ((A1 A2 B1 B2 class)) #"A1 = B1 /\ A2 = B2 -> sx_Cons A1 A2 = sx_Cons B1 B2" '(sylc sx_Cons_eq anl anr))

		# The forms of a type and of a list of types
		(def F local obl_tyCase ((X class) (dummy a set)) wff
			#"(X = sx_oAny \/ E. a (sx_isNat a /\ X = sx_oBv a)) \/ E. a (sx_isList__OTy a /\ X = sx_oCodeOf a)")
		(def F local obl_tysCase ((X class) (dummy a b set)) wff
			#"X = sx_Nil \/ E. a E. b ((sx_isOTy a /\ sx_isList__OTy b) /\ X = sx_Cons a b)")
		(define F (congr-lemmas F '((obl_tyCase 1 #t) (obl_tysCase 1 #t))))
		(theorem F obl_caseAnyAt ((bound a set))
			#"(sx_oAny = sx_oAny \/ E. a (sx_isNat a /\ sx_oAny = sx_oBv a)) \/ E. a (sx_isList__OTy a /\ sx_oAny = sx_oCodeOf a)"
			'(ax_mp (ax_mp mEqId orl) orl))
		(theorem F obl_caseAny () #"obl_tyCase sx_oAny" '(!! obl_caseAnyAt a))
		(theorem F obl_caseNilAt ((bound a b set)) #"sx_Nil = sx_Nil \/ E. a E. b ((sx_isOTy a /\ sx_isList__OTy b) /\ sx_Nil = sx_Cons a b)"
			'(ax_mp mEqId orl))
		(theorem F obl_caseNil () #"obl_tysCase sx_Nil" '(!! obl_caseNilAt a b))
		(theorem F obl_caseBv((a set)) #"sx_isNat a -> obl_tyCase (sx_oBv a)"
			`(orld @ orrd ,(put-names '() '((c xSetS)) (λ (lf eq) (lf '(and (sx_isNat c) (= (sx_oBv a) (sx_oBv c))) `(iand Lid ,same))))))
		(theorem F obl_caseCode ((a set)) #"sx_isList__OTy a -> obl_tyCase (sx_oCodeOf a)"
			`(orrd ,(put-names '() '((c xSetS)) (λ (lf eq) (lf '(and (sx_isList__OTy c) (= (sx_oCodeOf a) (sx_oCodeOf c))) `(iand Lid ,same))))))
		(theorem F obl_caseCons ((a b set)) #"sx_isOTy a /\ sx_isList__OTy b -> obl_tysCase (sx_Cons a b)"
			`(orrd ,(put-names '() '((c xSetS) (d xSetS))
				(λ (lf eq) (lf '(and (and (sx_isOTy c) (sx_isList__OTy d)) (= (sx_Cons a b) (sx_Cons c d))) `(iand Lid ,same))))))

		# Induction for {x | P}, CG and CGS the congruences of P for a type and for a list; the premises are proofs of P, the
		# last 2 with the hypotheses in the context
		(define (in cg set p) `(sylc (!! sx_abI x v ,cg) ,set ,p))
		(define (ty-ind f end cg cgs p-any p-bv p-code p-nil p-cons)
			`(Lsyl (!! sx_abE x v ,end) (!! ,f a b
				(ax_mp tru ,(in cg '(La1i sx_oAny_set) p-any))
				,(in cg '(Lsyl sx_oBv_set sx_indSet) p-bv)
				(exp ,(in cg '(La1i (ax_mp ws_setSet sx_oCodeOf_set)) p-code))
				(ax_mp tru ,(in cgs '(La1i sx_Nil_set) p-nil))
				(exp (exp (exp ,(in cgs '(La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) p-cons)))))))
		(define (cases f end)
			(ty-ind f end 'congr_obl_tyCase 'congr_obl_tysCase
				'(La1i obl_caseAny) 'obl_caseBv '(Lsyl obl_caseCode anl) '(La1i obl_caseNil) `(Lsyl obl_caseCons (iand (Lsyl anl (Lsyl anl anl)) anlr))))
		(theorem F pub obl_tyCases ((X class) (bound a set))
			#"sx_isOTy X -> (X = sx_oAny \/ E. a (sx_isNat a /\ X = sx_oBv a)) \/ E. a (sx_isList__OTy a /\ X = sx_oCodeOf a)"
			(cases 'sx_isOTyInd 'congr_obl_tyCase))
		(theorem F pub obl_tysCases ((X class) (bound a b set))
			#"sx_isList__OTy X -> X = sx_Nil \/ E. a E. b ((sx_isOTy a /\ sx_isList__OTy b) /\ X = sx_Cons a b)"
			(cases 'sx_isList__OTyInd 'congr_obl_tysCase))

		# The 3 kinds of types have different tags
		(theorem F obl_tagNe ((A B C D class) (ha #"xSet A") (hb #"xSet B") (hc #"xSet C") (hd #"xSet D") (h #"~ A = C")) #"~ pr A B = pr C D"
			'(mt (Lsyl anl (xInjD ha hb hc hd Lid)) h))
		(define T 'ws_setSet)
		(define N 'sxd_natvSet)
		(define Y 'sxd_trSet)
		(theorem F obl_bvAny ((X class)) #"~ yb_bv (natv X) = yo_any" `(obl_tagNe ,(num 0) ,N ,(num 2) ,(num 0) ,(ne 0 2)))
		(theorem F obl_bvCode ((X S class) (h #"xSet S")) #"~ yb_bv (natv X) = yb_code S" `(obl_tagNe ,(num 0) ,N ,(num 1) h ,(ne 0 1)))
		(theorem F obl_codeAny ((S class) (h #"xSet S")) #"~ yb_code S = yo_any" `(obl_tagNe ,(num 1) h ,(num 2) ,(num 0) ,(ne 1 2)))

		# What the induction proves of a type and of a list of types
		(def F local obl_tyOnly ((X class) (dummy t set)) wff #"A. t (sx_isOTy t -> yod_ty X = yod_ty t -> X = t)")
		(def F local obl_tysOnly ((X class) (dummy t set)) wff #"A. t (sx_isList__OTy t -> obl_same (yod_ty X) (yod_ty t) -> X = t)")
		(define F (congr-lemmas F '((obl_same 2 #t) (obl_tyOnly 1 #t) (obl_tysOnly 1 #t))))
		(define from-set `(ax_mp ,Y sxd_from1Set))
		# X is a type of 1 form with the decoder's equation EV, and T another: a proof for each form of T
		(define (only-ty ev p-any p-bv p-code)
			(let* ((q (λ (e) `(mEqTrd (opsSym ,(pth 'anl 'anl 'anl ev)) (mEqTrd ,(at 2 1) (mEqTrd (Lsyl congr_yod_ty ,(snd 'anr)) ,e)))))
					(of (λ (e p) `(!! opsElim c (exp ,(p (q `(Lsyl ,e ,(fst 'anr)))))))))
				`(!! iald t (exp (exp (Lmpd (Lsyl (!! obl_tyCases c) anlr) (eord (eord
					(exp ,(p-any `(mEqTrd (opsSym ,(pth 'anl 'anl 'anl ev)) (mEqTrd ,(at 2 1) (mEqTrd (Lsyl congr_yod_ty anr) (La1i yod_tyAny))))))
					,(of 'yod_tyBv p-bv)) ,(of 'yod_tyCodeOf p-code))))))))
		(define (no ne) (λ (q) `(sylc absurd (La1i ,ne) ,q)))
		(define (no-sym ne) (λ (q) `(sylc absurd (La1i ,ne) (opsSym ,q))))
		(theorem F obl_onlyBv ((a set)) #"sx_isNat a -> obl_tyOnly (sx_oBv a)"
			(only-ty 'yod_tyBv (no 'obl_bvAny)
				(λ (q) `(mEqTrd (Lsyl sx_oBv_eq (Lmpd ,(snd `(xInjD ,(num 0) ,N ,(num 0) ,N ,q)) (sylc natvInj ,(pth 'anl 'anl 'anl) anrl))) (opsSym anrr)))
				(no `(obl_bvCode ,from-set))))
		(theorem F obl_onlyAny () #"T. -> obl_tyOnly sx_oAny"
			(only-ty '(La1i yod_tyAny) (λ (q) '(opsSym anr)) (no-sym 'obl_bvAny) (no-sym `(obl_codeAny ,from-set))))
		# the hypothesis IH is of a list, at the list of the type IS
		(define (use ih is eq) `(Lmpd ,eq (Lmpd ,is (Lsyl (!! eal c) ,ih))))
		(theorem F obl_onlyCode ((a set)) #"sx_isList__OTy a /\ obl_tysOnly a -> obl_tyOnly (sx_oCodeOf a)"
			(only-ty '(Lsyl yod_tyCodeOf anl) (no `(obl_codeAny ,from-set)) (no-sym `(obl_bvCode ,from-set))
				(λ (q)
					`(mEqTrd (Lsyl sx_oCodeOf_eq ,(use (pth 'anl 'anl 'anl 'anr) 'anrl
						`(Lsyl obl_sameFrom (Lsyl obl_sameEq ,(snd `(xInjD ,(num 1) ,from-set ,(num 1) ,from-set ,q)))))) (opsSym anrr)))))
		# the same for a list: EV is the decoder's equation of X, SAME the statement that remains
		(define (only-tys ev p-nil p-cons)
			(let ((q (λ (e) `(mpbid (Lsyl congr_obl_same (iand ,(pth 'anl 'anl 'anl ev) (mEqTrd (Lsyl congr_yod_ty anr) ,e))) ,(at 2 1))))
					(qc `(mpbid (Lsyl congr_obl_same (iand ,(pth 'anl 'anl 'anl ev) (mEqTrd (Lsyl congr_yod_ty anrr) (sylc yod_tyCons ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anl 'anr))))) ,(at 2 1))))
				`(!! iald t (exp (exp (Lmpd (Lsyl (!! obl_tysCases c d) anlr) (eord
					(exp ,(p-nil (q '(La1i yod_tyNil))))
					(!! opsElim c (!! opsElim d (exp ,(p-cons qc)))))))))))
		(theorem F obl_onlyNil () #"T. -> obl_tysOnly sx_Nil"
			(only-tys '(La1i yod_tyNil) (λ (q) '(opsSym anr)) (λ (q) `(sylc absurd (La1i (obl_sameNil ,Y)) (Lsyl obl_sameSym ,q)))))
		(theorem F obl_onlyCons ((a b set))
			#"((sx_isOTy a /\ obl_tyOnly a) /\ sx_isList__OTy b) /\ obl_tysOnly b -> obl_tysOnly (sx_Cons a b)"
			(only-tys '(sylc yod_tyCons (Lsyl anl (Lsyl anl anl)) anlr) (λ (q) `(sylc absurd (La1i (obl_sameNil ,Y)) ,q))
				(λ (q)
					(let ((both `(Lsyl (obl_sameCons ,Y ,Y) ,q)) (g (pth 'anl 'anl 'anl)))
						`(mEqTrd (sylc sx_Cons_eq
							(Lmpd ,(fst both) (Lmpd ,(pth 'anr 'anl 'anl) (Lsyl (!! eal c) ,(pth g 'anl 'anl 'anr))))
							(Lmpd ,(snd both) (Lmpd ,(pth 'anr 'anl 'anr) (Lsyl (!! eal d) ,(pth g 'anr))))) (opsSym anrr))))))
		(theorem F obl_tysOnlyAll ((X class)) #"sx_isList__OTy X -> obl_tysOnly X"
			(ty-ind 'sx_isList__OTyInd 'congr_obl_tysOnly 'congr_obl_tyOnly 'congr_obl_tysOnly
				'obl_onlyAny 'obl_onlyBv '(Lsyl obl_onlyCode (iand anl (Lsyl (!! sx_abE x v congr_obl_tysOnly) (Lsyl sx_elOf anr)))) 'obl_onlyNil
				'(Lsyl obl_onlyCons (iand (iand (iand (Lsyl anl (Lsyl anl anl)) (Lsyl (!! sx_abE x v congr_obl_tyOnly) (Lsyl sx_elOf (Lsyl anr (Lsyl anl anl))))) anlr)
					(Lsyl (!! sx_abE x v congr_obl_tysOnly) (Lsyl sx_elOf anr))))))
		(theorem F obl_tysInjAt ((S class) (bound t set)) #"(sx_isList__OTy S /\ sx_isList__OTy t) /\ obl_same (yod_ty S) (yod_ty t) -> S = t"
			'(Lmpd anr (Lmpd anlr (Lsyl (!! eal t) (Lsyl obl_tysOnlyAll anll)))))
		(theorem F pub obl_tysInj ((S T class)) #"(sx_isList__OTy S /\ sx_isList__OTy T) /\ obl_same (yod_ty S) (yod_ty T) -> S = T"
			`(!! opsUse t (Lsyl sx_indSet (Lsyl anl anlr)) (mEqTrd (Lsyl obl_tysInjAt
				(iand (iand ,(pth 'anl 'anl 'anl) (mpbird (Lsyl congr_sx_isList__OTy anr) ,(pth 'anl 'anl 'anr)))
					(mpbird (Lsyl congr_obl_same (iand ,same (Lsyl congr_yod_ty anr))) (Lsyl anr anl)))) anr)))))
