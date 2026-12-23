# What is known of the parameters of a block
(define-library (backend object proof params)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof blocks) F) backend/object/proof/blocks:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/params"))
		(import-unit F backend/object/proof/blocks:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))

		# What is known of a name by its type alone
		(def F local obl_typeKnown ((K T class)) wff #"(sx_head K = sym_kAny <-> T = yo_any) /\ ~ sx_head K = sym_kNum")
		(define F (congr-lemmas F '((obl_typeKnown 2 #t))))
		(theorem F obl_knownOfType ((K T W class)) #"obl_typeKnown K T -> obl_knownAt K T W"
			`(iand anl (!! iald c1 (exp (sylc absurd anlr (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)))))))
		(theorem F obl_typeAny () #"T. -> obl_typeKnown sx_kAny yo_any"
			`(iand (ibid (La1i ,same) (La1i (La1i sx_headNode))) (La1i obl_headAny)))
		(theorem F obl_typeOther ((T class) (h #"~ T = yo_any")) #"T. -> obl_typeKnown sx_kOther T"
			`(iand (ibid (exp (sylc absurd (La1i ,(sx-sym-ne 'kOther 'kAny)) (mEqTrd (La1i (ax_mp sx_headNode Teqcom)) anr)))
				(exp (sylc absurd (La1i h) anr))) (La1i obl_headOther)))
		(define entry "(ws_if (sx_head T = sym_oAny) sx_kAny sx_kOther)")
		(theorem F obl_typeEntry ((T class)) (string-append "sx_isOTy T -> obl_typeKnown " entry " (yod_ty T)")
			(let* ((head (λ (eq) `(mEqTrd (Lsyl sx_headEq ,eq) (La1i sx_headNode))))
					(other (λ (eq con ty not-any)
						`(mpbird (Lsyl congr_obl_typeKnown (iand
							(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,(head eq)) (La1i ,(sx-sym-ne con 'oAny)))) (mEqTrd (Lsyl congr_yod_ty ,eq) ,ty)))
							(La1i (ax_mp tru (obl_typeOther ,not-any)))))))
				`(Lmpd (!! obl_tyCases a) (eord (eord
					(exp (mpbird (Lsyl congr_obl_typeKnown (iand (Lsyl ws_ifT ,(head 'anr)) (mEqTrd (Lsyl congr_yod_ty anr) (La1i yod_tyAny)))) (La1i (ax_mp tru obl_typeAny))))
					(!! opsElim a (exp ,(other 'anrr 'oBv '(Lsyl yod_tyBv anrl) 'obl_bvAny))))
					(!! opsElim a (exp ,(other 'anrr 'oCodeOf '(Lsyl yod_tyCodeOf anrl) `(obl_codeAny ,from-set))))))))

		# At the position J of the types is the name I + J
		(theorem F obl_msNat ((bound x n i set)) #"pNat (ms x) -> pNat x"
			(let ((zs `(!! iald i @ bitrd (La1i (bicom mMember)) @ bitrd (Lsyl (!! eal i) ,(snd 'anr)) (La1i mSuccBit))))
				`(!! opsUseNat n Lid @ Lsyl indNatCv (sylc finitePred ,zs ,(fst 'anr)))))
		(theorem F obl_posHere ((I J Y class)) #"pNat I -> Y = pAdd I J /\ J = mz -> I = Y" (proof (by lia :cert ((0 -1) (1 -1)))))
		(theorem F obl_posNext ((I J K Y class)) #"pNat I /\ pNat K -> Y = pAdd I J /\ J = ms K -> Y = pAdd (ms I) K" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F obl_posAfter ((I J K Y class)) #"pNat I /\ pNat K -> Y = pAdd I J /\ J = ms K -> I = Y -> paLT I I" (proof (by lia :cert ((1 -1) (0 -1) (2 -1)))))
		(theorem F obl_posOne ((J Y class)) #"pNat J -> Y = ms J -> Y = pAdd u1 J" (proof (by lia :cert ((0 1)))))
		(def F local obl_paramsOk ((S class) (dummy i y j t set)) wff
			#"A. i A. y A. j A. t ((sx_isNat i /\ sx_isNat y) /\ (pNat j /\ natv y = pAdd (natv i) j) -> pr j t e. yod_ty S -> obl_typeKnown (ol_known y (ol_params S i)) t)")
		(define F (congr-lemmas F '((obl_paramsOk 1 #t))))
		(theorem F obl_paramsNil () #"T. -> obl_paramsOk sx_Nil"
			`(!! iald i1 (!! iald y1 (!! iald j1 (!! iald t1 (exp (exp (Lsyl xNone (iand (La1i yod_tyNil) anr)))))))))
		(theorem F obl_paramsIs ((S I class) (bound y j t set))
			#"obl_paramsOk S /\ ((sx_isNat I /\ sx_isNat y) /\ (pNat j /\ natv y = pAdd (natv I) j)) -> pr j t e. yod_ty S -> obl_typeKnown (ol_known y (ol_params S I)) t"
			`(!! opsUse i1 (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)) (exp (mpbid
				(Lsyl congr_obl_typeKnown (iand (Lsyl congr_ol_known (iand ,same (Lsyl congr_ol_params (iand ,same anlr)))) ,same))
				(Lmpd anr (Lmpd
					(iand (iand (mpbird (Lsyl sx_indCong anlr) ,(pth (up 2) 'anr 'anl 'anl)) ,(pth (up 2) 'anr 'anl 'anr))
						(iand ,(pth (up 2) 'anr 'anr 'anl) (mEqTrd ,(pth (up 2) 'anr 'anr 'anr) (sylc pAddEq (Lsyl natvEq (opsSym anlr)) ,same))))
					(Lsyl (!! eal t) (Lsyl (!! eal j) (Lsyl (!! eal y) (Lsyl (!! eal i1) ,(pth (up 2) 'anl)))))))))))
		(theorem F obl_ifHead ((A B S C D class)) #"A = B -> ws_if (A = S) C D = ws_if (B = S) C D"
			`(casesd (exp (mEqTrd (Lsyl ws_ifT anr) (opsSym (Lsyl ws_ifT (mEqTrd (opsSym anl) anr)))))
				(exp (mEqTrd (Lsyl ws_ifF anr) (opsSym (Lsyl ws_ifF (mtbid (Lsyl Teqeq1 anl) anr)))))))
		(theorem F obl_isFalse ((X class)) #"sx_isBool X /\ ~ X = sx_True -> X = sx_False"
			`(Lmpd (Lsyl sx_isBoolInv anl) (eord (exp (sylc absurd anlr anr)) (exp anr))))
		(theorem F obl_entryOf((T R class)) (string-append "T. -> ws_if (sx_head (sx_arg1 (sx_Cons T R)) = sym_oAny) sx_kAny sx_kOther = " entry)
			'(Lsyl obl_ifHead (Lsyl sx_headEq (La1i sx_arg1Node))))
		(theorem F obl_paramsNext ((T R I class)) (string-append "sx_isList sxt_OTy (sx_Cons T R) /\\ sx_isNat I -> "
				"ol_params (sx_Cons T R) I = sx_Cons (sx_kBind I " entry ") (ol_params R (nat_inc I))")
			`(mEqTrd (sylc obq_paramsCons anl anr) (sylc sx_Cons_eq (sylc sx_kBind_eq ,same (La1i (ax_mp tru obl_entryOf))) ,same)))
		(theorem F obl_paramsCons ((a l set)) #"(sx_isOTy a /\ sx_isList sxt_OTy l) /\ obl_paramsOk l -> obl_paramsOk (sx_Cons a l)"
			(let* ((g (λ (d) (pth (up (+ d 1)) 'anl))) (a-ty (λ (d) (fst (g d)))) (l-ty (λ (d) (snd (g d))))
					(typing (λ (d) (at (+ d 1) 1)))
					(i-ty (λ (d) (fst (fst (typing d))))) (y-ty (λ (d) (snd (fst (typing d))))) (sum (λ (d) (snd (snd (typing d)))))
					(list-ty (λ (d) `(sylc sx_isList_Cons (Lsyl sx_isOTy_el ,(a-ty d)) ,(l-ty d))))
					(next (λ (d) `(Lsyl obl_paramsNext (iand ,(list-ty d) ,(i-ty d)))))
					(binds (λ (d) `(mpbid (Lsyl obl_isBinds ,(next d)) (sylc ol_paramsTy ,(list-ty d) ,(i-ty d)))))
					(known (λ (d by) `(mEqTrd (Lsyl congr_ol_known (iand ,same ,(next d))) ,by))))
				`(!! iald i1 (!! iald y1 (!! iald j1 (!! iald t1 (exp (exp (Lmpd
					(Lsyl (bi1i (!! sxd_consAt k1)) (mpbid (Lsyl obl_elR (sylc yod_tyCons ,(a-ty 1) (Lsyl sx_isList__OTyMem ,(l-ty 1)))) anr))
					(eord
						(exp (mpbird (Lsyl congr_obl_typeKnown (iand
								,(known 2 (mps 'obq_knownYes (binds 2) (y-ty 2)
									`(mpbird ,(mps 'sxa_eqV (i-ty 2) (y-ty 2)) ,(mps 'natvInj (i-ty 2) (y-ty 2)
										`(sylc obl_posHere (Lsyl natvNat ,(i-ty 2)) (iand ,(sum 2) anrl)))))) anrr))
							(Lsyl obl_typeEntry ,(a-ty 2))))
						(!! opsElim k1 (exp ,(let* ((k-nat `(Lsyl (!! obl_msNat k1 n1 i2) (mpbid (Lsyl abp_natC anrl) ,(fst (snd (typing 2))))))
								(nats `(iand (Lsyl natvNat ,(i-ty 2)) ,k-nat)) (sums `(iand ,(sum 2) anrl)))
							`(mpbird (Lsyl congr_obl_typeKnown (iand
									,(known 2 `(Lmpd (Lsyl obl_isFalse (iand ,(mps 'nat_eqTy (i-ty 2) (y-ty 2))
											(mtbird ,(mps 'sxa_eqV (i-ty 2) (y-ty 2)) (mtd (Lsyl ordIrrefl (Lsyl natvNat ,(i-ty 2))) (exp (Lmpd (Lsyl natvEq anr) (Lsyl (sylc obl_posAfter ,nats ,sums) anl)))))))
										,(mps 'obq_knownNo (binds 2) (y-ty 2)))) ,same))
								(Lmpd anrr (Lsyl (!! obl_paramsIs y1 k1 t1) (iand ,(pth (up 3) 'anr) (iand (iand (Lsyl nat_incTy ,(i-ty 2)) ,(y-ty 2)) (iand ,k-nat
									(mEqTrd (sylc obl_posNext ,nats ,sums) (sylc pAddEq (opsSym (Lsyl sxa_incV ,(i-ty 2))) ,same)))))))))))))))))))))
		(theorem F obl_paramsAll ((S class)) #"sx_isList sxt_OTy S -> obl_paramsOk S"
			`(Lsyl (!! sx_abE u v congr_obl_paramsOk) (!! sx_isListInd a l
				(ax_mp (ax_mp tru obl_paramsNil) (ax_mp sx_Nil_set (!! sx_abI u v congr_obl_paramsOk)))
				(exp (exp (sylc (!! sx_abI u v congr_obl_paramsOk) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl obl_paramsCons (iand (iand (Lsyl sx_isOTy_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE u v congr_obl_paramsOk) (Lsyl sx_elOf anr))))))))))
		(theorem F obl_typeOf ((G class) (i t set) (bound x set)) #"pr i (pr t x) e. G -> pr i t e. yb_types G"
			'(Lsyl (bi2i (!! obl_typesAt x)) (Lsyl (!! iex x) Lid)))
		(define one '(ax_mp sx_isNat_Z sx_isNat_B1))
		(define one-is '(mEqTr (ax_mp sx_isNat_Z natv_B1) (ax_mp natv_Z Tb1eq)))
		(theorem F pub obl_paramsKnown ((S G class))
			#"sx_isList__OTy S /\ yb_types G = sxd_from1 (yod_ty S) -> obl_known (ol_params S (sx_B1 sx_Z)) G"
			`(!! iald y1 (!! iald t1 (!! iald x1 (exp (exp (!! opsUse i1 (La1i sxd_natvSet)
				(Lmpd (Lsyl (bi1i (!! sxd_from1At j1)) (mpbid (Lsyl obl_elR ,(pth (up 3) 'anr))
						(Lsyl (!! obl_typeOf x1) (sylc xElL (Lsyl xEq1 (opsSym anr)) anlr))))
					(!! opsElim j1 (exp ,(let* ((y-ty (at 4 1)) (is `(mEqTrd (opsSym ,(at 4 3)) anrl))
							(j-nat `(Lsyl (!! obl_msNat j1 n1 i2) (mpbid (Lsyl abp_natC ,is) (Lsyl natvNat ,y-ty)))))
						`(Lsyl obl_knownOfType (Lmpd anrr (Lsyl (!! obl_paramsIs y1 j1 t1) (iand (Lsyl obl_paramsAll (Lsyl sx_isList__OTyInst ,(pth (up 4) 'anl)))
							(iand (iand (La1i ,one) ,y-ty) (iand ,j-nat (mEqTrd ,(mps 'obl_posOne j-nat is) (sylc pAddEq (La1i (ax_mp ,one-is Teqcom)) ,same)))))))))))))))))))
		))
