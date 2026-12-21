(define-library (backend amd64 step table)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step sNode) F) backend/amd64/step/sNode:)
		(prefix (only (backend amd64 step bkLcong) F) backend/amd64/step/bkLcong:)
		(prefix (only (backend amd64 step insFun) F) backend/amd64/step/insFun:)
		(prefix (only (backend amd64 block encM) F) backend/amd64/block/encM:)
		(prefix (only (backend amd64 block table) F) backend/amd64/block/table:)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-ne bkM-suc)
		(only (backend amd64 step inv) p4c-num p4c-paren p4c-st p4c-st-groups p4c-st-e p4c-st-inj)
		(prefix (only (backend amd64 step insFun) bkLc-tab) insFun:)
		(only (backend amd64 block sNode) bkA bkE bkS_nApp)
		(only (backend amd64 step auto) tags-ne)
		(only (backend amd64 step sNode) clash)
		(only (backend amd64 block table) bkL-n3 bkL-flip bkL-tAS bkL-noLt bkL-tEQ bkL-tGET bkL-tImm bkL-neg bkL-lift))
	(export F bkLc-tab p4cL-stE p4cL-stTree)
	(begin
		(define F (unit "backend/amd64/step/table"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/sNode:F)
		(import-unit F backend/amd64/step/bkLcong:F)
		(import-unit F backend/amd64/step/insFun:F)
		(import-unit F backend/amd64/block/encM:F)
		(import-unit F backend/amd64/block/table:F)
		(define bkLc-tab insFun:bkLc-tab)
		(theorem F p4cL_k0Nat () #"pNat p4_k0" (bkM-nat 21))
		(theorem F p4cL_bsNat ((L J class)) #"pNat (p4c_bs L J)" '(ax_mp p4cL_k0Nat bkS_TaddNat))
		(theorem F p4cL_totalNat ((L class)) #"pNat (p4c_total L)" 'p4cL_bsNat)
		(theorem F p4cL_caBase ((L class)) #"pNat (bk_addr (p4c_total L))"
			'(bk_addrNat p4cL_totalNat))
		(theorem F p4c_caNat ((L D C class)) #"p4c_src L D -> pNat C -> pNat (p4c_ca L C)"
			'(exp @ sylc pAddNat (La1i p4cL_caBase) (sylc pMulNat (La1i tu8) anr)))
		(theorem F p4c_caPlus ((L D C N class))
			#"p4c_src L D -> pNat C -> pNat N -> pAdd (p4c_ca L C) (pMul u8 N) = p4c_ca L (pAdd C N)"
			'(exp @ exp @ mEqTrd
				(Daddass (La1i p4cL_caBase) (sylc pMulNat (La1i tu8) anlr) (sylc pMulNat (La1i tu8) anr))
				(Taddeq2d (opsSym (Dmuladd (La1i tu8) anlr anr)))))
		(theorem F p4cL_caCong ((L C C2 class)) #"C = C2 -> p4c_ca L C = p4c_ca L C2"
			'(Taddeq2d (Tmuleq2d Lid)))
		(theorem F p4c_xaCell ((L N I S class))
			#"pNat I -> pNat S -> pAdd (pAdd S I) u1 = N -> p4c_xa L N (bk_num I) = p4c_ca L S"
			(mm1-proof
				(let* ((nI (bkA 3 1)) (nS (bkA 3 2)) (eq (bkA 3 3)))
					(let*
						((G2 (lambda (p) (list 'Lsyl p 'anll)))
							(G4 (lambda (p) (list 'Lsyl p '(Lsyl anl (Lsyl anl (Lsyl anl anr)))))))
						(let*
							((NI (list 'bkS_Tsyl3 'bkS_numInj '(Lsyl indNatCv (Lsyl anl anr)) (G2 nI) '(opsSym (Lsyl anl (Lsyl anr anr)))))
								(NIe '(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr (Lsyl anr anr)))))
							(let*
								((YI (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Taddeq2d (list 'opsSym NI))) (list 'mEqTrd '(Lsyl anr (Lsyl anr anr)) (list 'opsSym (G2 eq))))))
								(with-dummies (aux1) (bkE 3 (list 'Lsyl 'p4cL_caCong (list 'sylc '(bkS_Tthe (!! exeqd n (aneq2d (aneq2d (Lsyl Teqeq1 (Lsyl Taddeq1 (Lsyl Taddeq1 (bi2i mSetEq)))))))) nS (list '!! 'iald 'y (list 'exp (list 'ibid (list 'Lcom12 (list '!! 'eex 'n (list 'Lcom12 (list 'exp (bkS_nApp 'bkS_ncan (list '(Lsyl indNatCv anlr) (G2 nS) (G2 nI) YI)))))) (list 'exp (list '!! 'opsUseNat 'i (list 'Lsyl nI 'anll) (list '!! 'put 'n (list 'exp (list 'iand '(mpbird (Lsyl bFin anl) (Lsyl anl (Lsyl anr anr))) (list 'iand (list 'opsSym (list 'Lsyl 'bkS_NnumCong NIe)) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Taddeqd '(Lsyl anr (Lsyl anl anr)) NIe)) (G4 eq)))))))))))))))))))))
		(theorem F p4c_bsZero ((L class)) #"p4c_bs L mz = p4_k0"
			'(ax_mp tru @ mEqTrd (Taddeq2d (La1i bkS_sumZero)) (Dadd02 (La1i p4cL_k0Nat))))
		(theorem F p4c_idxPlus ((L D class) (j M T set) (Q N class))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> pNat Q -> pNat N -> p4c_idx L j M T (pAdd Q N) = pAdd (p4c_idx L j M T Q) N"
			(let* ((nQ (bkA 6 5)) (nN (bkA 6 6)) (S '(La1i bkS_sumNat)))
				(let* ((nX (list 'sylc 'pAddNat S (list 'sylc 'pAddNat S nQ))))
					(bkE 6
						(list 'opsSym
							(list 'mEqTrd (list 'Daddass '(La1i p4cL_bsNat) nX nN)
								(list 'Taddeq2d (list 'mEqTrd (list 'Daddass S (list 'sylc 'pAddNat S nQ) nN) (list 'Taddeq2d (list 'Daddass S nQ nN))))))))))
		# Slot counts: `p4c_size` is `bk_size` at the nodes of R3.2.3
		(def F local p4cL_older ((f set) (dummy h set)) wff
			#"(~ p4c_load f /\ ~ p4c_unary f) /\ ~ E. h f = ir_fMem h")
		(theorem F p4cL_szOld ((L J M T class) (bound f a k h set))
			#"(~ E. f E. a E. k ((bk_node L J M T = ir_op f a k /\ p4c_load f) \/ (bk_node L J M T = ir_eff f a k /\ p4c_store f)) /\ ~ E. f E. a E. k (bk_node L J M T = ir_op f a k /\ p4c_unary f)) /\ ~ E. h E. k bk_node L J M T = ir_op (ir_fMem h) cz k -> p4c_size L J M T = bk_size L J M T"
			'(mEqTrd (Lsyl wr_iteF anll) (mEqTrd (Lsyl wr_iteF anlr) (Lsyl wr_iteF anr))))
		# `X` is `ir_op f a k`, its heads sets: then `bk_isOp`, and a second such reading has the same head
		(theorem F p4cL_isOpC ((X F A K class) (bound f a k set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"X = ir_op F A K -> bk_isOp X"
			'(!! bkS_duse f hF @ exp @ !! bkS_duse a hA @ exp @ !! bkS_duse k hK @ exp @ Lsyl bkS_isOpI
				(mEqTrd an3l (bkS_n3Eq (opsSym anllr) (opsSym anlr) (opsSym anr)))))
		(theorem F p4cL_hdC ((X I F A K F2 A2 K2 class) (hI #"ir_isSet I") (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K")
				(hF2 #"ir_isSet F2") (hA2 #"ir_isSet A2") (hK2 #"ir_isSet K2"))
			#"X = ir_pair I (ir_pair F (ir_pair A K)) -> X = ir_pair I (ir_pair F2 (ir_pair A2 K2)) -> F = F2"
			'(exp @ Lsyl anl @ Lsyl (ir_pairInjC hF (ir_pairIsSet hA hK) hF2 (ir_pairIsSet hA2 hK2)) @ Lsyl anr @ Lsyl
				(ir_pairInjC hI (ir_pairIsSet hF (ir_pairIsSet hA hK)) hI (ir_pairIsSet hF2 (ir_pairIsSet hA2 hK2)))
				(sylc ir_eqtr3 anl anr)))
		(theorem F p4cL_opHd ((X F A K class) (f a k set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"X = ir_op f a k -> X = ir_op F A K -> f = F"
			'(p4cL_hdC ir_czIsSet ir_setIsSet ir_setIsSet ir_setIsSet hF hA hK))
		(theorem F p4cL_unaryCong ((F G class)) #"F = G -> (p4c_unary F <-> p4c_unary G)"
			'(oreqd (oreqd (oreqd Teqeq1 Teqeq1) Teqeq1) Teqeq1))
		(theorem F p4cL_loadCong ((F G class)) #"F = G -> (p4c_load F <-> p4c_load G)" '(oreqd Teqeq1 Teqeq1))
		(theorem F p4cL_storeCong ((F G class)) #"F = G -> (p4c_store F <-> p4c_store G)" '(oreqd Teqeq1 Teqeq1))
		(theorem F p4cL_opNoMem ((X class) (f a k set) (bound f2 a2 k2 set))
			#"X = ir_op f a k -> ~ p4c_load f -> ~ E. f2 E. a2 E. k2 ((X = ir_op f2 a2 k2 /\ p4c_load f2) \/ (X = ir_eff f2 a2 k2 /\ p4c_store f2))"
			'(exp @ nexd @ nexd @ nexd @ sem_orN
				(mtd anr
					(exp @ mpbird
						(Lsyl p4cL_loadCong (sylc (p4cL_opHd ir_setIsSet ir_setIsSet ir_setIsSet) anll (Lsyl anl anr))) anrr))
				(sem_nanl (Lsyl (bkS_nNe sem_neOE) anl))))
		(theorem F p4cL_opNoUn ((X class) (f a k set) (bound f2 a2 k2 set))
			#"X = ir_op f a k -> ~ p4c_unary f -> ~ E. f2 E. a2 E. k2 (X = ir_op f2 a2 k2 /\ p4c_unary f2)"
			'(exp @ nexd @ nexd @ nexd @ mtd anr
				(exp @ mpbird
					(Lsyl p4cL_unaryCong (sylc (p4cL_opHd ir_setIsSet ir_setIsSet ir_setIsSet) anll (Lsyl anl anr))) anrr)))
		(theorem F p4cL_szOp ((L J M T class) (f a k set))
			#"bk_node L J M T = ir_op f a k -> p4cL_older f -> p4c_size L J M T = bk_size L J M T"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(exp @ Lsyl p4cL_szOld @ iand (iand (sylc p4cL_opNoMem anl (Lsyl anll anr)) (sylc p4cL_opNoUn anl (Lsyl anlr anr)))
					(nexd @ nexd @ mtd (Lsyl anr anr)
						(exp @ !! put h @ exp @ mEqTrd
							(sylc (p4cL_opHd (ir_pairIsSet ir_n9IsSet ir_setIsSet) ir_czIsSet ir_setIsSet)
								(Lsyl anll anr) (Lsyl anr anr))
							(sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))))))
		(theorem F p4cL_szNot ((L J M T class))
			#"~ (bk_isOp (bk_node L J M T) \/ bk_isEff (bk_node L J M T)) -> p4c_size L J M T = bk_size L J M T"
			(with-dummies (aux1 aux2 aux3)
				`(Lsyl p4cL_szOld @ iand
					(iand
						(con3 @ !! eex f @ !! eex a @ !! eex k @ eori (Lsyl orl (Lsyl bkS_isOpI anl)) (Lsyl orr (Lsyl bkL_isEffI anl)))
						(con3 @ !! eex f @ !! eex a @ !! eex k @ Lsyl orl (Lsyl bkS_isOpI anl)))
					(con3 @ !! eex h @ !! eex k @ Lsyl orl (p4cL_isOpC (ir_pairIsSet ir_n9IsSet ir_setIsSet) ir_czIsSet ir_setIsSet)))))
		(theorem F p4c_sizeExit ((L J M T class) (x set))
			#"bk_node L J M T = ir_exit x -> p4c_size L J M T = Tb1 u1"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				`(mEqTrd
					(Lsyl p4cL_szNot (sem_orN ,(bkL-n3 (bkL-flip 'sem_neOX)) ,(bkL-n3 (bkL-flip 'sem_neEX))))
					bk_sizeExit)))
		(theorem F p4c_sizeJmp ((L J M T class) (x a set))
			#"bk_node L J M T = ir_jmp x a -> p4c_size L J M T = pAdd (pMul u4 (bk_len a)) u2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				`(mEqTrd
					(Lsyl p4cL_szNot (sem_orN ,(bkL-n3 (bkL-flip 'sem_neOJ)) ,(bkL-n3 (bkL-flip 'sem_neEJ))))
					bk_sizeJmp)))
		(theorem F p4c_sizeBr ((L J M T class) (x b c set))
			#"bk_node L J M T = ir_br x b c -> p4c_size L J M T = Tb0 (Tb1 u1)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				`(mEqTrd
					(Lsyl p4cL_szNot (sem_orN ,(bkL-n3 (bkL-flip 'sem_neOB)) ,(bkL-n3 (bkL-flip 'sem_neEB))))
					bk_sizeBr)))
		# `A f -> p4cL_older f` by the trees of `bkS_nTree`
		(define (no t u) `(mtd (La1i (notnot1 tru)) (exp (Lmpd (La1i mEqId) (imp ,(clash t u))))))
		(define t-unary '(or (or (or (atom 13 ir_czIsSet) (atom 14 ir_czIsSet)) (atom 5 ir_czIsSet)) (atom 12 ir_czIsSet)))
		(define t-load '(or (atom 6 ir_czIsSet) (atom 15 ir_czIsSet)))
		(define (older t)
			`(iand (iand ,(no t t-load) ,(no t t-unary)) ,(no t '(ex h3 (atom 9 ir_setIsSet)))))
		(define pair-set '(ir_pairIsSet ir_setIsSet ir_setIsSet))
		(theorem F p4cL_oldImm ((L D V class) (f set) (bound l v s h e set))
			#"(E. l ((f = ir_fConst1 l \/ f = ir_fConst64 l) /\ V = l) \/ E. v E. s (f = ir_fAddr v s /\ V = p4c_cv L v)) \/ E. h E. e (f = ir_fTable h e /\ V = p4c_ta L D (bk_tix (p4_old D) h)) -> p4cL_older f"
			(older
				`(or
					(or (ex l (and (or (atom 0 ir_setIsSet) (atom 1 ir_setIsSet)))) (ex v (ex s (and (atom 8 ,pair-set)))))
					(ex h (ex e (and (atom 10 ,pair-set)))))))
		(theorem F p4cL_szI0 ((L D J M T V class) (f a k set) (bound l v0 s0 h0 e0 set))
			#"bk_node L J M T = ir_op f a k -> (E. l ((f = ir_fConst1 l \/ f = ir_fConst64 l) /\ V = l) \/ E. v0 E. s0 (f = ir_fAddr v0 s0 /\ V = p4c_cv L v0)) \/ E. h0 E. e0 (f = ir_fTable h0 e0 /\ V = p4c_ta L D (bk_tix (p4_old D) h0)) -> bk_size L J M T = u2"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (let
				((two
						(lambda (v s in cong)
							`(Lcom12 @ !! eex ,v @ !! eex ,s @ Lcom12 @ exp @ sylc (! bk_sizeImm L D J M T _ f a k) anl
								(Lsyl ,in
									(!! put w @ exp @ !! put x @ exp @ iand
										(mEqTrd (Lsyl anl (Lsyl anr (Lsyl anr anr)))
											(sylc ir_pairEq (La1i mEqId)
												(sylc ir_pairEq (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl anr))) (Lsyl (bi2i mSetEq) (Lsyl eqcom anl)))))
										(Lsyl ,cong (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl anr))))))))))
				`(eord
					(eord (exp @ sylc (! bk_sizeImm L D J M T V f a k) anl (Lsyl orl (Lsyl orl anr)))
						,(two 'v0 's0 '(Lsyl orl orr) 'bkLc_k_bk_cv_1))
					,(two 'h0 'e0 'orr '(Lsyl bkLc_k_bk_ta_2 bkLc_k_bk_tix_1))))))
		(theorem F p4c_sizeMem ((L J M T class) (h k set))
			#"bk_node L J M T = ir_op (ir_fMem h) cz k -> p4c_size L J M T = u2"
			(with-dummies (aux1 aux2)
				`(!! bkS_duse f (ir_pairIsSet ir_n9IsSet ir_setIsSet) @ exp @ !! bkS_duse a ir_czIsSet @ exp @ Lmpd
					(mEqTrd anll (bkS_n3Eq (opsSym anlr) (opsSym anr) (La1i mEqId))) @ exp @ mEqTrd
					(Lsyl wr_iteF @ sylc p4cL_opNoMem anr (Lsyl ,(no '(atom 9 ir_setIsSet) t-load) (Lsyl anlr anl)))
					(mEqTrd
						(Lsyl wr_iteF @ sylc p4cL_opNoUn anr (Lsyl ,(no '(atom 9 ir_setIsSet) t-unary) (Lsyl anlr anl)))
						(Lsyl wr_iteT @ !! put h2 @ exp @ !! put k2 @ exp @ mEqTrd (Lsyl anll (Lsyl anl (Lsyl anr anr)))
							(bkS_n3Eq (sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl anr)))) (La1i mEqId)
								(Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))))))
		(theorem F p4c_sizeImm ((L D J M T V class) (f a k set))
			#"bk_node L J M T = ir_op f a k -> p4c_immV L D f V /\ a = cz -> p4c_size L J M T = u2"
			(with-dummies (aux1 aux2 aux3 aux4) '(exp @ Lmpd (Lsyl anl anr) @ eord
				(exp @ mEqTrd (sylc p4cL_szOp anll (Lsyl p4cL_oldImm anr)) (sylc p4cL_szI0 anll anr))
				(Lcom12 @ !! eex h @ Lcom12 @ exp @ Lsyl p4c_sizeMem @ mEqTrd anll
					(bkS_n3Eq (Lsyl anl anr) (Lsyl anr anlr) (La1i mEqId))))))
		(theorem F p4c_sizeAS ((L J M T class) (f a k set))
			#"bk_node L J M T = ir_op f a k -> (f = ir_fAdd64 \/ f = ir_fSub64) -> p4c_size L J M T = u4"
			`(exp @ mEqTrd (sylc p4cL_szOp anl (Lsyl ,(older '(or (atom 3 ir_czIsSet) (atom 4 ir_czIsSet))) anr)) (imp bk_sizeAS)))
		(define (size-of F tree bk)
			`(!! bkS_duse f ,F @ exp @ mEqTrd
				(sylc p4cL_szOp (mEqTrd anl (bkS_n3Eq (opsSym anr) (La1i mEqId) (La1i mEqId))) (Lsyl ,(older tree) anr))
				(Lsyl ,bk anl)))
		(theorem F p4c_sizeEq ((L J M T class) (a k set) (bound f set))
			#"bk_node L J M T = ir_op ir_fEq64 a k -> p4c_size L J M T = Tb1 (Tb1 u1)"
			(size-of '(ir_pairIsSet ir_n2IsSet ir_czIsSet) '(atom 2 ir_czIsSet) 'bk_sizeEq))
		(theorem F p4c_sizeLt ((L J M T class) (a k set) (bound f set))
			#"bk_node L J M T = ir_op ir_fLtU64 a k -> p4c_size L J M T = bk_ltN"
			(size-of '(ir_pairIsSet ir_n11IsSet ir_czIsSet) '(atom 11 ir_czIsSet) 'bk_sizeLt))
		(theorem F p4c_sizeGet ((L J M T class) (e a k set) (bound f set))
			#"bk_node L J M T = ir_op (ir_fGet e) a k -> p4c_size L J M T = Tb1 u4"
			(size-of '(ir_pairIsSet ir_n7IsSet ir_setIsSet) '(atom 7 ir_setIsSet) 'bk_sizeGet))
		(theorem F p4c_sizeSet ((L J M T class) (e a k set))
			#"bk_node L J M T = ir_eff (ir_eSet e) a k -> p4c_size L J M T = Tb1 u4"
			(with-dummies (aux1 aux2 aux3 aux4)
				`(!! bkS_duse f (ir_pairIsSet ir_n1IsSet ir_setIsSet) @ exp @ Lmpd
					(mEqTrd anl (bkS_n3Eq (opsSym anr) (La1i mEqId) (La1i mEqId))) @ exp @ mEqTrd
					(Lsyl p4cL_szOld @ iand
						(iand
							(nexd @ nexd @ nexd @ sem_orN (sem_nanl (mtd (Lsyl bkS_notOpEff anr) (La1i bkS_isOpI)))
								(mtd (La1i (ax_mp tru (sem_orN (La1i ,(tags-ne 1 'ir_setIsSet 0 'ir_czIsSet)) (La1i ,(tags-ne 1 'ir_setIsSet 2 'ir_czIsSet)))))
									@ exp @ mpbird
									(Lsyl p4cL_storeCong @ sylc
										(p4cL_hdC ir_n1IsSet (ir_pairIsSet ir_n1IsSet ir_setIsSet) ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet)
										(Lsyl anl anll) (Lsyl anl anr)) anrr))
							(Lsyl (con3 (!! eex f2 @ !! eex a2 @ !! eex k2 @ Lsyl bkS_isOpI anl)) (Lsyl bkS_notOpEff anr)))
						(nexd @ nexd @ mtd (Lsyl bkS_notOpEff anr)
							(La1i (p4cL_isOpC (ir_pairIsSet ir_n9IsSet ir_setIsSet) ir_czIsSet ir_setIsSet))))
					(Lsyl bk_sizeSet anr))))
		(theorem F p4cL_unNoLoad ((f set)) #"p4c_unary f -> ~ p4c_load f" (no t-unary t-load))
		(theorem F p4cL_loadNotOther ((f set) (bound h set))
			#"p4c_load f -> ~ ((E. h f = ir_fMem h \/ (f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fTrunc8)) \/ f = ir_fZext8)"
			(no t-load
				'(or (or (ex h (atom 9 ir_setIsSet)) (or (or (atom 13 ir_czIsSet) (atom 14 ir_czIsSet)) (atom 12 ir_czIsSet))) (atom 5 ir_czIsSet))))
		# A byte access is not a wide one
		(theorem F p4c_wide8 ((f set)) #"f = ir_fLoad8 \/ f = ir_eStore8 -> ~ p4c_wide f"
			(no '(or (atom 6 ir_czIsSet) (atom 0 ir_czIsSet)) '(or (atom 15 ir_czIsSet) (atom 2 ir_czIsSet))))
		(theorem F p4c_loadNotStore ((f set)) #"p4c_load f -> ~ p4c_store f"
			(no '(or (atom 6 ir_czIsSet) (atom 15 ir_czIsSet)) '(or (atom 0 ir_czIsSet) (atom 2 ir_czIsSet))))
		# The kind `cong` is about, at `place` of the condition, gives the size
		(define (size-by place cong)
			`(Lsyl wr_iteT @
				!! put f2 @ exp @ !! put a2 @ exp @ !! put k2 @ exp @ ,@place iand
				(mEqTrd (Lsyl anl (Lsyl anr (Lsyl anr anr)))
					(bkS_n3Eq (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl (Lsyl anr anr))))
						(Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl anr))) (Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))
				(mpbird (Lsyl ,cong (Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr)))) (Lsyl anr (Lsyl anr (Lsyl anr anr))))))
		(theorem F p4c_sizeUn ((L J M T class) (f a k set))
			#"bk_node L J M T = ir_op f a k -> p4c_unary f -> p4c_size L J M T = Tb1 u1"
			(with-dummies (aux1)
				`(exp @ mEqTrd (Lsyl wr_iteF @ sylc p4cL_opNoMem anl (Lsyl p4cL_unNoLoad anr)) ,(size-by '() 'p4cL_unaryCong))))
		(theorem F p4c_sizeLoad ((L J M T class) (f a k set))
			#"bk_node L J M T = ir_op f a k -> p4c_load f -> p4c_size L J M T = Tb0 (Tb1 u4)"
			(with-dummies (aux1) `(exp ,(size-by '(orld @) 'p4cL_loadCong))))
		(theorem F p4c_sizeStore ((L J M T class) (f a k set))
			#"bk_node L J M T = ir_eff f a k -> p4c_store f -> p4c_size L J M T = Tb0 (Tb1 u4)"
			(with-dummies (aux1) `(exp ,(size-by '(orrd @) 'p4cL_storeCong))))
		(theorem F p4cL_iteNat ((p wff) (A B class) (hA #"pNat A") (hB #"pNat B")) #"pNat (wr_ite p A B)"
			'(ax_mp tru @ casesd (exp @ mpbird (Lsyl bNatCong (Lsyl wr_iteT anr)) (La1i hA))
				(exp @ mpbird (Lsyl bNatCong (Lsyl wr_iteF anr)) (La1i hB))))
		(theorem F p4cL_sizeNat ((L J M T class)) #"pNat (p4c_size L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
				'(p4cL_iteNat (gd0 (gd1 tu4)) (p4cL_iteNat (gd1 tu1) (p4cL_iteNat tu2 pTheNat)))))
		# The supported fragment: blocks, groups, branch positions
		(theorem F p4cL_srcBlk ((L D class) (j set))
			#"p4c_src L D -> word_below (bk_nb L) j -> p4c_blockOk L D j"
			(with-dummies (aux1)
				'(Lsyl (!! get i @ bi1d @ imeqd xBelowIdx (Lsyl p4cLc_k_blockOk_2 (bi2i mSetEq)))
					(Lsyl anl anr))))
		(theorem F p4cL_endOkEnd ((L J M T class)) #"p4c_endOk L J M T -> bk_isEnd (bk_node L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) '(eori (Lsyl orr (!! eximi x anl)) (Lsyl orl (!! eximi x @ !! eximi a anl)))))
		(theorem F p4cL_midNotBr ((L D J M T class)) #"p4c_midOk L D J M T -> ~ bk_isBr (bk_node L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34)
				(let
					((kind (lambda (ne) `(!! eex f @ !! eex a @ !! eex k @ Lsyl ,(bkL-n3 ne) anl))))
					`(eori (eori ,(kind 'sem_neOB) ,(kind 'sem_neEB)) (eori ,(kind 'sem_neOB) ,(kind 'sem_neEB))))))
		(theorem F p4cL_brLt ((L D J class) (M set))
			#"p4c_blockOk L D J -> word_below (ms (bk_n L J)) M -> bk_isBr (bk_node L J M mz) -> paLT M (bk_n L J)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				'(exp @ exp @ Lmpd
					(mpbid (sylc bkS_TltSucc (word_belowNat anlr) (La1i pTheNat)) (Lsyl anr anlr)) @ eord
					(exp anr)
					(exp @ sylc bkL_endNot (Lsyl p4cL_endOkEnd (Lsyl anl @ Lsyl anr @ Lsyl anr an3l))
						(Lsyl orr @ mpbid (Lsyl bkL_isBrCong @ Lsyl bkS_nCongM anr) (Lsyl anr anl))))))
		(theorem F p4cL_blkGrp ((L D J class) (m set))
			#"p4c_blockOk L D J -> word_below (bk_n L J) m -> p4c_grpOk L D J m"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(Lsyl (!! get i @ bi1d @ imeqd xBelowIdx (Lsyl p4cLc_k_grpOk_3 (bi2i mSetEq)))
					(Lsyl anr (Lsyl anr anr)))))
		(theorem F p4cL_blkEnd ((L D J class)) #"p4c_blockOk L D J -> p4c_endOk L J (bk_n L J) mz"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) '(Lsyl anl (Lsyl anr anr))))
		(theorem F p4cL_glenEx ((L D J class) (M set) (bound g set))
			#"p4c_blockOk L D J -> word_below (ms (bk_n L J)) M -> E. g bk_glen L J M g"
			(with-dummies (aux1 aux2)
				'(exp @ casesd
					(exp @ Lmpd
						(sylc p4cL_blkGrp anll (iand (Lsyl anl anlr) (bkS_Tsyl3 p4cL_brLt anll anlr anr))) @
						eord (exp @ sylc absurd (Lsyl p4cL_midNotBr anr) (Lsyl anr anl))
						(exp @ Lsyl (!! eex x @ !! eex b @ !! eex c @ Lsyl (!! eximi g anl) anrr) anr))
					(exp @ sylc bkL_glenI (La1i tu1) (orld @ iand anr (La1i mEqId))))))
		(theorem F p4cL_glEx ((L D J class) (M set))
			#"p4c_blockOk L D J -> word_below (ms (bk_n L J)) M -> paLT mz (bk_gl L J M) /\ (bk_isBr (bk_node L J M mz) -> paLT u1 (bk_gl L J M))"
			'(exp @ !! opsUse g (sylc p4cL_glenEx anl anr) @ mpbird
				(aneqd (Lsyl ordLtCongR @ Lsyl bkL_glUniq anr)
					(imeq2d @ Lsyl ordLtCongR @ Lsyl bkL_glUniq anr)) (Lsyl bkL_glPos anr)))
		(theorem F p4cL_midKind ((L D J M T class))
			#"p4c_midOk L D J M T -> bk_isOp (bk_node L J M T) \/ bk_isEff (bk_node L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
				(let*
					((op '(Lsyl orl @ !! eex f @ !! eex a @ !! eex k @ Lsyl bkS_isOpI anl))
						(eff '(Lsyl orr @ !! eex f @ !! eex a @ !! eex k @ Lsyl bkL_isEffI anl)) (both `(eori ,op ,eff)))
					`(eori ,both ,both))))
		(theorem F p4cL_grpBr ((L D J class) (M set) (bound x b c g t set))
			#"p4c_blockOk L D J -> word_below (ms (bk_n L J)) M -> bk_isBr (bk_node L J M mz) -> E. x E. b E. c ((bk_node L J M mz = ir_br x b c /\ p4c_arg L J M mz x (ir_tWord ir_w1)) /\ E. g (bk_glen L J M g /\ A. t (word_below g t -> paLT mz t -> (ms t = g /\ p4c_endOk L J M t) \/ (paLT (ms t) g /\ p4c_midOk L D J M t))))"
			'(exp @ exp @ Lmpd
				(sylc p4cL_blkGrp anll (iand (Lsyl anl anlr) (bkS_Tsyl3 p4cL_brLt anll anlr anr))) @ eord
				(exp @ sylc absurd (Lsyl p4cL_midNotBr anr) (Lsyl anr anl))
				(exp @ Lsyl (!! eximi x @ !! eximi b @ !! eximi c @ iand anl anrr) anr)))
		(theorem F p4cL_brAt ((L D J M G class) (T set) (bound t set))
			#"A. t (word_below G t -> paLT mz t -> (ms t = G /\ p4c_endOk L J M t) \/ (paLT (ms t) G /\ p4c_midOk L D J M t)) -> word_below G T -> paLT mz T -> (ms T = G /\ p4c_endOk L J M T) \/ (paLT (ms T) G /\ p4c_midOk L D J M T)"
			'(!! get t @ bi1d @ imeqd xBelowIdx @ imeqd (Lsyl ordLtCongR (bi2i mSetEq)) @ oreqd
				(aneqd (Lsyl Teqeq1 @ Lsyl Tsuceq (bi2i mSetEq)) (Lsyl p4cLc_k_endOk_3 (bi2i mSetEq)))
				(aneqd (Lsyl word_ltCongL @ Lsyl Tsuceq (bi2i mSetEq))
					(Lsyl p4cLc_k_midOk_4 (bi2i mSetEq)))))
		(theorem F p4cL_kindZ ((L J class) (M T set) (bound x b c set))
			#"T = mz -> E. x E. b E. c (bk_node L J M mz = ir_br x b c /\ p4c_arg L J M mz x (ir_tWord ir_w1)) -> E. x E. b E. c (bk_node L J M T = ir_br x b c /\ p4c_arg L J M T x (ir_tWord ir_w1))"
			'(bi2d @ !! exeqd x @ !! exeqd b @ !! exeqd c @ aneqd (Lsyl Teqeq1 bkLc_k_bk_node_3)
				p4cLc_k_arg_3))
		(theorem F p4cL_kindT ((L D J M G T class) (P wff))
			#"(ms T = G /\ p4c_endOk L J M T) \/ (paLT (ms T) G /\ p4c_midOk L D J M T) -> ((p4c_midOk L D J M T /\ (bk_isOp (bk_node L J M T) \/ bk_isEff (bk_node L J M T))) \/ P) \/ (p4c_endOk L J M T /\ bk_isEnd (bk_node L J M T))"
			'(eori (Lsyl orr (iand anr (Lsyl p4cL_endOkEnd anr)))
				(Lsyl orl (Lsyl orl (iand anr (Lsyl p4cL_midKind anr))))))
		(theorem F p4c_kind ((L D class) (j M T set) (bound x b c set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> (p4c_midOk L D j M T /\ (bk_isOp (bk_node L j M T) \/ bk_isEff (bk_node L j M T))) \/ (T = mz /\ E. x E. b E. c (bk_node L j M T = ir_br x b c /\ p4c_arg L j M T x (ir_tWord ir_w1))) \/ (p4c_endOk L j M T /\ bk_isEnd (bk_node L j M T))"
			(mm1-proof
				(let*
					((blk (list 'sylc 'p4cL_srcBlk (bkA 4 1) (bkA 4 2))) (wM (bkA 4 3)) (wT (bkA 4 4))
						(nT (list 'word_belowNat (bkA 4 4))) (nM (list 'word_belowNat (bkA 4 3))))
					(let*
						((GB (list 'bkS_Tsyl3 'p4cL_grpBr (bkL-lift blk 1) (bkL-lift wM 1) 'anr))
							(GL1 '(Lsyl bkL_glUniq (orld (iand anr (La1i mEqId))))))
						(let*
							((T0 (list 'sylc 'bkL_lt1 (bkL-lift nT 1) (list 'mpbid (list 'Lsyl 'ordLtCongR GL1) (list 'Lsyl 'anr (bkL-lift wT 1))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
								(bkE 4 `(casesd (exp (Lmpd (Lsyl bkS_TzeroLe ,(bkL-lift nT 1)) (eord (exp (Lsyl orl (Lsyl orr (iand (Lsyl Teqcom anr) (sylc p4cL_kindZ (Lsyl Teqcom anr) (Lsyl (!! eximi x (!! eximi b (!! eximi c anl))) (anwl ,GB))))))) (exp (!! opsUse g (Lsyl (!! eex x (!! eex b (!! eex c anr))) (anwl ,GB)) (Lsyl p4cL_kindT (bkS_Tsyl3 p4cL_brAt (Lsyl anr anr) (mpbid (Lsyl xBelowBound (Lsyl bkL_glUniq (Lsyl anl anr))) ,(bkL-lift wT 3)) (Lsyl anr anl)))))))) (exp (Lmpd (mpbid (sylc bkS_TltSucc ,(bkL-lift nM 1) (La1i pTheNat)) (Lsyl anr ,(bkL-lift wM 1))) (eord (exp (Lmpd (sylc p4cL_blkGrp ,(bkL-lift blk 2) (iand (Lsyl anl ,(bkL-lift wM 2)) anr)) (eord (exp (Lsyl orl (Lsyl orl (iand (mpbird (Lsyl p4cLc_k_midOk_4 ,(bkL-lift T0 2)) anr) (Lsyl p4cL_midKind (mpbird (Lsyl p4cLc_k_midOk_4 ,(bkL-lift T0 2)) anr)))))) (exp (sylc absurd (Lsyl anr anll) (Lsyl (!! eex x (!! eex b (!! eex c (Lsyl bkL_isBrI (Lsyl anl anl))))) anr)))))) (exp (Lsyl orr (iand (mpbird (bitrd (Lsyl p4cLc_k_endOk_2 anr) (Lsyl p4cLc_k_endOk_3 ,(bkL-lift T0 1))) (Lsyl p4cL_blkEnd ,(bkL-lift blk 2))) (Lsyl p4cL_endOkEnd (mpbird (bitrd (Lsyl p4cLc_k_endOk_2 anr) (Lsyl p4cLc_k_endOk_3 ,(bkL-lift T0 1))) (Lsyl p4cL_blkEnd ,(bkL-lift blk 2))))))))))))))))))
		(theorem F p4c_idxBr ((L D class) (j M set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> bk_isBr (bk_node L j M mz) -> paLT u1 (bk_gl L j M) /\ (paLT (ms M) (ms (bk_n L j)) /\ paLT mz (bk_gl L j (ms M)))"
			(mm1-proof
				(let*
					((blk (list 'sylc 'p4cL_srcBlk (bkA 4 1) (bkA 4 2))) (wM (bkA 4 3)) (br (bkA 4 4))
						(nM (list 'word_belowNat (bkA 4 3))))
					(let* ((P2 (list 'sylc 'bkL_ltS nM (list 'bkS_Tsyl3 'p4cL_brLt blk wM br))))
						(refine
							(bkE 4
								`(iand (Lmpd ,br (Lsyl anr (sylc p4cL_glEx ,blk ,wM))) (iand ,P2 (!! opsUseNat m (Lsyl pSuccNat ,nM) (mpbid (Lsyl ordLtCongR (Lsyl bkLc_k_bk_gl_2 anrr)) (Lsyl anl (sylc p4cL_glEx (anwl ,blk) (iand anrl (mpbird (Lsyl word_ltCongL anrr) (anwl ,P2)))))))))))))))
		# The size graphs at a natural, and their prefix sums below the totals
		(theorem F p4cL_szAt ((L J M T class)) #"pNat T -> x_at (p4c_szG L J M) T = p4c_size L J M T"
			(with-dummies ()
				'(!! opsUseNat t Lid @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
					(La1i @ bkS_nxatSet (!! eximi e anr p4cL_sizeNat) @ !! ax_gen c @ !! relationAt t2 s @ exp @
						Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl p4cLc_k_size_3 @ Lsyl (bi2i mSetEq) anl))
					(Lsyl p4cLc_k_size_3 anrr))))
		(theorem F p4cL_gszAt ((L J M class)) #"pNat M -> x_at (p4c_gszG L J) M = p4c_gsz L J M"
			'(!! opsUseNat m Lid @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
				(La1i @ bkS_nxatSet (!! eximi e anr bkS_sumNat) @ !! ax_gen c @ !! relationAt m2 s @ exp @
					Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl p4cLc_k_gsz_2 @ Lsyl (bi2i mSetEq) anl))
				(Lsyl p4cLc_k_gsz_2 anrr)))
		(theorem F p4cL_bszAt ((L J class)) #"pNat J -> x_at (p4c_bszG L) J = p4c_bsz L J"
			'(!! opsUseNat j Lid @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
				(La1i @ bkS_nxatSet (!! eximi e anr bkS_sumNat) @ !! ax_gen c @ !! relationAt j2 s @ exp @
					Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl p4cLc_k_bsz_1 @ Lsyl (bi2i mSetEq) anl))
				(Lsyl p4cLc_k_bsz_1 anrr)))
		(theorem F p4cL_szH ((L J M N class) (bound i set))
			#"A. i (word_below N i -> pNat (x_at (p4c_szG L J M) i))"
			(with-dummies () '(!! ax_gen i @ mpbird (Lsyl bNatCong (Lsyl p4cL_szAt (word_belowNat Lid))) (La1i p4cL_sizeNat))))
		(theorem F p4cL_gszH ((L J N class) (bound i set))
			#"A. i (word_below N i -> pNat (x_at (p4c_gszG L J) i))"
			'(!! ax_gen i @ mpbird (Lsyl bNatCong (Lsyl p4cL_gszAt (word_belowNat Lid))) (La1i bkS_sumNat)))
		(theorem F p4cL_bszH ((L N class) (bound i set)) #"A. i (word_below N i -> pNat (x_at (p4c_bszG L) i))"
			'(!! ax_gen i @ mpbird (Lsyl bNatCong (Lsyl p4cL_bszAt (word_belowNat Lid))) (La1i bkS_sumNat)))
		(theorem F p4cL_bsLt ((F J X N class))
			#"pNat X -> paLT (pAdd (bk_sum F J) X) N -> paLT (pAdd (pAdd p4_k0 (bk_sum F J)) X) (pAdd p4_k0 N)"
			'(exp @ mpbird (Lsyl word_ltCongL (Daddass (La1i p4cL_k0Nat) (La1i bkS_sumNat) anl))
				(bkS_Tsyl3 wrW_ltAddL (sylc pAddNat (La1i bkS_sumNat) anl) (La1i p4cL_k0Nat) anr)))
		(theorem F p4cL_k0Le ((A B class))
			#"pNat A -> (paLT A B \/ A = B) -> (paLT (pAdd p4_k0 A) (pAdd p4_k0 B) \/ pAdd p4_k0 A = pAdd p4_k0 B)"
			'(eord (exp @ orld @ bkS_Tsyl3 wrW_ltAddL anl (La1i p4cL_k0Nat) anr) (exp @ orrd @ Taddeq2d anr)))
		(theorem F p4cL_bsCancel ((F J X K Y class))
			#"pNat X -> pNat Y -> pAdd (pAdd p4_k0 (bk_sum F J)) X = pAdd (pAdd p4_k0 (bk_sum F K)) Y -> pAdd (bk_sum F J) X = pAdd (bk_sum F K) Y"
			'(exp @ exp @ Lmpd
				(mEqTrd (opsSym (Daddass (La1i p4cL_k0Nat) (La1i bkS_sumNat) anll))
					(mEqTrd anr (Daddass (La1i p4cL_k0Nat) (La1i bkS_sumNat) anlr)))
				(bkS_Tsyl3 word_cancel (sylc pAddNat (La1i bkS_sumNat) anll) (sylc pAddNat (La1i bkS_sumNat) anlr)
					(La1i p4cL_k0Nat))))
		(theorem F p4c_idxLt ((L D class) (j M T q set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> word_below (p4c_size L j M T) q -> pNat (p4c_idx L j M T q) /\ paLT (p4c_idx L j M T q) (p4c_total L)"
			(mm1-proof
				(let*
					((nat (lambda (k) (list 'word_belowNat (bkA 5 k))))
						(lt (lambda (k) (list 'Lsyl 'anr (bkA 5 k)))))
					(let*
						((S1
								(bkS_nApp 'bkS_sumLt (list '(La1i pTheNat) '(La1i p4cL_szH) (nat 4) (lt 4) (nat 5) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_szAt (nat 4))) (lt 5))))))
						(let*
							((S2 (bkS_nApp 'bkS_sumLt (list '(La1i (pSuccNat pTheNat)) '(La1i p4cL_gszH) (nat 3) (lt 3) '(La1i (bkS_TaddNat bkS_sumNat)) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_gszAt (nat 3))) S1)))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
								(bkE 5 (list 'iand '(La1i (bkS_TaddNat p4cL_bsNat)) (list 'sylc 'p4cL_bsLt '(La1i (bkS_TaddNat bkS_sumNat)) (bkS_nApp 'bkS_sumLt (list '(La1i pTheNat) '(La1i p4cL_bszH) (nat 2) (lt 2) '(La1i (bkS_TaddNat bkS_sumNat)) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_bszAt (nat 2))) S2))))))))))))
		# Slot indexes are injective on node phases
		(theorem F p4cL_in1 ((L J M class) (T q set))
			#"word_below (bk_gl L J M) T -> word_below (p4c_size L J M T) q -> paLT (pAdd (p4c_ns L J M T) q) (p4c_gsz L J M)"
			(with-dummies (aux1 aux2)
				(bkE 2
					(bkS_nApp 'bkS_sumLt
						(list '(La1i pTheNat) '(La1i p4cL_szH) '(word_belowNat anl) '(Lsyl anr anl)
							'(word_belowNat anr)
							'(mpbird (Lsyl ordLtCongR (Lsyl p4cL_szAt (word_belowNat anl))) (Lsyl anr anr)))))))
		(theorem F p4cL_in2 ((L J class) (M T q set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> word_below (p4c_size L J M T) q -> paLT (pAdd (p4c_gs L J M) (pAdd (p4c_ns L J M T) q)) (p4c_bsz L J)"
			(with-dummies (aux1 aux2)
				(bkE 3
					(bkS_nApp 'bkS_sumLt
						(list '(La1i (pSuccNat pTheNat)) '(La1i p4cL_gszH) '(word_belowNat anll)
							'(Lsyl anr anll) '(La1i (bkS_TaddNat bkS_sumNat))
							'(mpbird (Lsyl ordLtCongR (Lsyl p4cL_gszAt (word_belowNat anll)))
								(sylc p4cL_in1 anlr anr)))))))
		(define (bkL-s2 wM wT wq) (list 'bkS_Tsyl3 'p4cL_in2 wM wT wq))
		(theorem F p4cL_inj1 ((L J M class) (T q T2 q2 set))
			#"word_below (bk_gl L J M) T -> word_below (p4c_size L J M T) q -> word_below (bk_gl L J M) T2 -> word_below (p4c_size L J M T2) q2 -> pAdd (p4c_ns L J M T) q = pAdd (p4c_ns L J M T2) q2 -> T = T2 /\ q = q2"
			(mm1-proof
				(let*
					((nat (lambda (k) (list 'word_belowNat (bkA 5 k))))
						(lt (lambda (k) (list 'Lsyl 'anr (bkA 5 k)))))
					(with-dummies (aux1 aux2)
						(bkE 5
							(bkS_nApp 'bkS_sumUniq
								(list '(La1i pTheNat) '(La1i p4cL_szH) (nat 1) (lt 1) (nat 3) (lt 3) (nat 2) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_szAt (nat 1))) (lt 2)) (nat 4) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_szAt (nat 3))) (lt 4)) (bkA 5 5))))))))
		(theorem F p4cL_inj2 ((L J class) (M T q M2 T2 q2 set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> word_below (p4c_size L J M T) q -> word_below (ms (bk_n L J)) M2 -> word_below (bk_gl L J M2) T2 -> word_below (p4c_size L J M2 T2) q2 -> pAdd (p4c_gs L J M) (pAdd (p4c_ns L J M T) q) = pAdd (p4c_gs L J M2) (pAdd (p4c_ns L J M2 T2) q2) -> M = M2 /\ pAdd (p4c_ns L J M T) q = pAdd (p4c_ns L J M2 T2) q2"
			(mm1-proof
				(let*
					((nat (lambda (k) (list 'word_belowNat (bkA 7 k))))
						(lt (lambda (k) (list 'Lsyl 'anr (bkA 7 k)))) (NA '(La1i (bkS_TaddNat bkS_sumNat))))
					(with-dummies (aux1 aux2)
						(bkE 7
							(bkS_nApp 'bkS_sumUniq
								(list '(La1i (pSuccNat pTheNat)) '(La1i p4cL_gszH) (nat 1) (lt 1) (nat 4) (lt 4) NA (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_gszAt (nat 1))) (list 'sylc 'p4cL_in1 (bkA 7 2) (bkA 7 3))) NA (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_gszAt (nat 4))) (list 'sylc 'p4cL_in1 (bkA 7 5) (bkA 7 6))) (bkA 7 7))))))))
		(theorem F p4cL_inj3 ((L class) (j M T q j2 M2 T2 q2 set))
			#"(word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> (word_below (bk_nb L) j2 /\ word_below (ms (bk_n L j2)) M2) /\ (word_below (bk_gl L j2 M2) T2 /\ word_below (p4c_size L j2 M2 T2) q2) -> p4c_idx L j M T q = p4c_idx L j2 M2 T2 q2 -> j = j2 /\ pAdd (p4c_gs L j M) (pAdd (p4c_ns L j M T) q) = pAdd (p4c_gs L j M2) (pAdd (p4c_ns L j M2 T2) q2)"
			(mm1-proof
				(let*
					((wj '(Lsyl anll anll)) (wM '(Lsyl anlr anll)) (wT '(Lsyl anrl anll))
						(wq '(Lsyl anrr anll)) (wj2 '(Lsyl anll anlr)) (wM2 '(Lsyl anlr anlr))
						(wT2 '(Lsyl anrl anlr)) (wq2 '(Lsyl anrr anlr)) (NA '(La1i (bkS_TaddNat bkS_sumNat)))
						(nat (lambda (w) (list 'word_belowNat w))) (lt (lambda (w) (list 'Lsyl 'anr w))))
					(let*
						((L3
								(bkS_nApp 'bkS_sumUniq (list '(La1i pTheNat) '(La1i p4cL_bszH) (nat wj) (lt wj) (nat wj2) (lt wj2) NA (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_bszAt (nat wj))) (bkL-s2 wM wT wq)) NA (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4cL_bszAt (nat wj2))) (bkL-s2 wM2 wT2 wq2)) (list 'bkS_Tsyl3 'p4cL_bsCancel NA NA 'anr)))))
						(let* ((JJ (list 'opsSym (list 'Lsyl 'anl L3))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
								(bkE 3 (list 'iand (list 'Lsyl 'anl L3) (list 'mEqTrd (list 'Lsyl 'anr L3) (list 'Taddeqd (list 'Lsyl 'p4cLc_k_gs_1 JJ) (list 'Lsyl 'Taddeq1 (list 'Lsyl 'p4cLc_k_ns_1 JJ))))))))))))
		(theorem F p4cL_idxInj ((L class) (j M T q j2 M2 T2 q2 set))
			#"(word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> (word_below (bk_nb L) j2 /\ word_below (ms (bk_n L j2)) M2) /\ (word_below (bk_gl L j2 M2) T2 /\ word_below (p4c_size L j2 M2 T2) q2) -> p4c_idx L j M T q = p4c_idx L j2 M2 T2 q2 -> (j = j2 /\ M = M2) /\ (T = T2 /\ q = q2)"
			(mm1-proof
				(let*
					((wj '(Lsyl anll anll)) (wM '(Lsyl anlr anll)) (wT '(Lsyl anrl anll))
						(wq '(Lsyl anrr anll)) (wj2 '(Lsyl anll anlr)) (wM2 '(Lsyl anlr anlr))
						(wT2 '(Lsyl anrl anlr)) (wq2 '(Lsyl anrr anlr)) (NA '(La1i (bkS_TaddNat bkS_sumNat)))
						(nat (lambda (w) (list 'word_belowNat w))) (lt (lambda (w) (list 'Lsyl 'anr w))))
					(let* ((I3 '(bkS_Tsyl3 p4cL_inj3 anll anlr anr)))
						(let* ((JJ (list 'opsSym (list 'Lsyl 'anl I3))))
							(let*
								((wM2 (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'Tsuceq (list 'Lsyl 'bkLc_k_bk_n_1 JJ))) wM2)) (wT2 (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'bkLc_k_bk_gl_1 JJ)) wT2)) (wq2 (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'p4cLc_k_size_1 JJ)) wq2)))
								(let* ((I2 (bkS_nApp 'p4cL_inj2 (list wM wT wq wM2 wT2 wq2 (list 'Lsyl 'anr I3))))) (let* ((MM (list 'opsSym (list 'Lsyl 'anl I2)))) (let* ((I1 (bkS_nApp 'p4cL_inj1 (list wT wq (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'bkLc_k_bk_gl_2 MM)) wT2) (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'p4cLc_k_size_2 MM)) wq2) (list 'mEqTrd (list 'Lsyl 'anr I2) (list 'Lsyl 'Taddeq1 (list 'Lsyl 'p4cLc_k_ns_2 MM))))))) (refine (bkE 3 (list 'iand (list 'iand (list 'Lsyl 'anl I3) (list 'Lsyl 'anl I2)) I1))))))))))))
		(theorem F p4cL_srcHeaps ((L D class)) #"p4c_src L D -> p4c_heapsOk D"
			(with-dummies (aux1 aux2) '(Lsyl anr (Lsyl anr (Lsyl anl (Lsyl anr anr))))))
		(theorem F p4cL_idx0 ((L J class)) #"p4c_idx L J mz mz mz = p4c_bs L J"
			'(ax_mp tru @ mEqTrd
				(Taddeq2d @ mEqTrd (Taddeq2d @ mEqTrd (Dadd02 (La1i bkS_sumNat)) (La1i bkS_sumZero)) @ mEqTrd
					(Dadd02 (La1i bkS_sumNat)) (La1i bkS_sumZero)) (Dadd02 (La1i p4cL_bsNat))))
		(theorem F p4c_idxBlock ((L D j class))
			#"p4c_src L D -> pNat j -> paLT j (bk_nb L) -> p4c_idx L j mz mz mz = p4c_bs L j /\ (paLT mz (ms (bk_n L j)) /\ paLT mz (bk_gl L j mz))"
			(mm1-proof
				(let*
					((ij '(Lsyl anrr anl)) (ee '(Lsyl mZeroBridge anr)) (src '(Lsyl anll anll))
						(lt '(Lsyl anr anll)))
					(with-dummies (aux1 aux2)
						(bkE 3
							`(iand (La1i p4cL_idx0)
								(iand (La1i (bkS_NzLtS pTheNat)) (!! opsUseNat i ,(bkA 3 2) (!! opsUseZero e (mpbid (Lsyl ordLtCongR (mEqTrd (Lsyl bkLc_k_bk_gl_1 ,ij) (Lsyl bkLc_k_bk_gl_2 ,ee))) (Lsyl anl (sylc p4cL_glEx (sylc p4cL_srcBlk ,src (iand (Lsyl anrl anl) (mpbird (Lsyl word_ltCongL ,ij) ,lt))) (iand (Lsyl finiteZero anr) (mpbird (Lsyl word_ltCongL ,ee) (La1i (bkS_NzLtS pTheNat))))))))))))))))
		# The slot table: the startup slots, then the node phases
		(theorem F p4cL_stCong ((T D Q Q2 E E2 class))
			#"Q = Q2 -> E = E2 -> (p4_st T D Q E <-> p4_st T D Q2 E2)"
			(let* ((it '(aneqd (Lsyl Teqeq1 anl) (Lsyl Teqeq1 anr)))
					(chain (λ (n) (fold (λ (acc _) `(oreqd ,acc ,it)) it (iota 1 1 n)))))
				`(exp (oreqd (oreqd (oreqd ,(chain 7) ,(chain 4)) ,(chain 5)) ,(chain 5)))))
		(theorem F p4cL_Eat ((L D class) (i c set) (bound j m t q set))
			#"bytes_at (p4c_E L D) i c <-> (word_below p4_k0 i /\ p4_st (p4c_total L) D i c) \/ E. j E. m E. t E. q ((i = p4c_idx L j m t q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) m) /\ (word_below (bk_gl L j m) t /\ word_below (p4c_size L j m t) q))) /\ p4c_ins L D j m t q c)"
			'(!! relationAt a b @ exp @ oreqd
				(aneqd (Lsyl xBelowIdx anl) (sylc p4cL_stCong (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))
				(!! exeqd j @ !! exeqd m @ !! exeqd t @ !! exeqd q @ aneqd
					(aneq1d (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl)))
					(Lsyl p4cLc_k_ins_6 (Lsyl (bi2i mSetEq) anr)))))
		(theorem F p4cL_idxGe ((L J M T Q class)) #"~ paLT (p4c_idx L J M T Q) p4_k0"
			'(ax_mp tru @ sylc bkP4_leN (La1i p4cL_k0Nat)
				(bkS_Tsyl3 bkI_leTr (La1i p4cL_k0Nat) (sylc bkL_addLe (La1i p4cL_k0Nat) (La1i bkS_sumNat))
					(sylc bkL_addLe (La1i p4cL_bsNat) (La1i (bkS_TaddNat bkS_sumNat))))))
		(theorem F p4cL_stTotal ((L K class)) #"pNat K -> paLT K p4_k0 -> paLT K (p4c_total L)"
			'(exp @ Lmpd (La1i @ ax_mp bkS_sumNat @ ax_mp p4cL_k0Nat bkL_addLe) @ eord
				(exp @ bkS_Tsyl3 ordTrans (Lsyl anl anl) (Lsyl anr anl) anr) (exp @ mpbid (Lsyl ordLtCongR anr) (Lsyl anr anl))))
		# A block slot is not a startup slot
		(theorem F p4cL_idxNotSt ((L D class) (i set) (J M T Q E class))
			#"i = p4c_idx L J M T Q -> ~ (word_below p4_k0 i /\ p4_st (p4c_total L) D i E)"
			'(Lsyl (con3 (Lsyl anr anl)) (mpbird (noteqd (Lsyl word_ltCongL Lid)) (La1i p4cL_idxGe))))
		# `p4_st` by cases: `(leaf n)` proves `G -> (Q = n /\ E = e_n) -> P`, the result `G -> p4_st T D Q E -> P`
		(define (p4cL-or hs) (fold (λ (acc h) (list 'eord acc h)) (car hs) (cdr hs)))
		(define (p4cL-stTree leaf)
			(let loop ((i 0) (ns p4c-st-groups) (gs '()))
				(if (null? ns) (p4cL-or (reverse gs))
					(loop (+ i (car ns)) (cdr ns) (cons (p4cL-or (map leaf (iota i 1 (+ i (car ns))))) gs)))))
		# The startup slots' entries: `p4cL_stE<k>` is `x_at (p4c_E L D) k = e_k`
		(define (p4cL-stE k) (string->symbol (string-append "p4cL_stE" (number->string k))))
		# A term of the strings of inv.scm as a value of (mm0 env); `L` and `D` are the variables
		(define (p4cL-ch s) (car (string->list s)))
		(define (p4cL-app xs) (if (null? (cdr xs)) (car xs) (cons (car (car xs)) (cdr xs))))
		(define (p4cL-items cs)
			(let loop ((cs cs) (cur '()) (acc '()))
				(if (or (null? cs) (memv (car cs) (map p4cL-ch '(" " "(" ")"))))
					(let ((acc (if (null? cur) acc (cons (let ((x (string->symbol (list->string (reverse cur))))) (if (memq x '(L D)) x (list x))) acc))))
						(cond
							((null? cs) (cons (reverse acc) '()))
							((eqv? (car cs) (p4cL-ch ")")) (cons (reverse acc) (cdr cs)))
							((eqv? (car cs) (p4cL-ch " ")) (loop (cdr cs) '() acc))
							(else (let ((r (p4cL-items (cdr cs)))) (loop (cdr r) '() (cons (p4cL-app (car r)) acc))))))
					(loop (cdr cs) (cons (car cs) cur) acc))))
		(define (p4cL-term s) (p4cL-app (car (p4cL-items (string->list s)))))
		# `e_k` is a set; slot `k` is it by its numeral, the other leaves having others; no block slot is below `p4_k0`
		(define (p4cL-stEPf k)
			(let*
				((ex (list 'ax_mp (case (car (list-ref p4c-st k)) ((mov) 'bkL_okMovI) ((sub) 'bkL_okE3) (else 'bkL_okE2)) '(!! bkL_mat e)))
					(is (p4cL-stTree (λ (n) (if (= n k) '(La1i anr) (list 'La1i (list 'Lsyl (list 'ax_mp (bkM-ne k n) 'absurd) 'anl))))))
					(below `(iand anrl (mpbird (Lsyl word_ltCongL anrr) (La1i ,(bkM-lt k 21)))))
					(nb '(!! eex j (!! eex m (!! eex t (!! eex q (Lsyl (Lsyl (con3 anr) (mpbird (noteqd (Lsyl word_ltCongL Lid)) (La1i p4cL_idxGe))) anll)))))))
				`(ax_mp tru (!! opsUseNat i (La1i ,(bkM-nat k)) (mEqTrd (Lsyl x_atCong (opsSym anrr))
					(sylc bkS_nxatSet (La1i ,ex) (!! iald c (bitrd (La1i (!! p4cL_Eat j m t q)) (bitrd (Lsyl bior2 (Lsyl (Lcon2 ,nb) ,below))
						(bitrd (Lsyl bian1 ,below) (bitrd (sylc p4cL_stCong anrr (La1i mEqId))
							(ibid ,is (La1i ,(p4c-st-inj k '(iand (La1i mEqId) Lid)))))))))))))))
		(generate F
			(λ (env param)
				(map
					(λ (k)
						(list 'local
							(list 'theorem (p4cL-stE k) '((reg L class ()) (reg D class ())) '()
								(list 'wceq (p4cL-term (string-append "x_at (p4c_E L D) " (p4c-paren (p4c-num k)))) (p4cL-term (p4c-st-e k))))
							(p4cL-stEPf k)))
					(iota 0 1 (length p4c-st)))))
		# A startup slot holds its entry: `K` below `p4_k0` is one of their numerals
		(define (p4cL-stAtPf n)
			(if (= n 0) '(exp (sylc absurd (Lsyl ordZeroLeast anl) anr))
				`(exp (Lmpd (mpbid (sylc bkS_TltSucc anl (La1i ,(bkM-nat (- n 1)))) (mpbird (La1i (ax_mp ,(bkM-suc (- n 1)) ordLtCongR)) anr))
					(eord (Lsyl ,(p4cL-stAtPf (- n 1)) anl)
						(La1i (mpbird (sylc p4cL_stCong Lid (mEqTrd (Lsyl x_atCong Lid) (La1i ,(p4cL-stE (- n 1)))))
							,(p4c-st-inj (- n 1) '(iand (La1i mEqId) (La1i mEqId))))))))))
		(theorem F p4cL_stAt ((L D K class))
			#"pNat K -> paLT K p4_k0 -> p4_st (p4c_total L) D K (x_at (p4c_E L D) K)"
			(p4cL-stAtPf (length p4c-st)))
		(theorem F p4cL_rowC ((L D class) (j M T q j1 m1 t1 q1 i c set))
			#"j1 = j -> m1 = M -> t1 = T -> q1 = q -> ((i = p4c_idx L j1 m1 t1 q1 /\ ((word_below (bk_nb L) j1 /\ word_below (ms (bk_n L j1)) m1) /\ (word_below (bk_gl L j1 m1) t1 /\ word_below (p4c_size L j1 m1 t1) q1))) /\ p4c_ins L D j1 m1 t1 q1 c <-> (i = p4c_idx L j M T q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q))) /\ p4c_ins L D j M T q c)"
			(let*
				((hj (bkA 4 1)) (hm (bkA 4 2)) (ht (bkA 4 3)) (hq (bkA 4 4))
					(s (lambda (h) (list 'Lsyl '(bi1i mSetEq) h))))
				(bkE 4
					`(aneqd
						(aneqd
							(Lsyl Teqeq2
								(mEqTrd (Lsyl p4cLc_k_idx_1 ,hj) (mEqTrd (Lsyl p4cLc_k_idx_2 ,hm) (mEqTrd (Lsyl p4cLc_k_idx_3 ,ht) (Lsyl p4cLc_k_idx_4 ,hq)))))
							(aneqd
								(aneqd (Lsyl xBelowIdx ,(s hj)) (bitrd (Lsyl xBelowBound (Lsyl Tsuceq (Lsyl bkLc_k_bk_n_1 ,hj))) (Lsyl xBelowIdx ,(s hm))))
								(aneqd (bitrd (Lsyl xBelowBound (mEqTrd (Lsyl bkLc_k_bk_gl_1 ,hj) (Lsyl bkLc_k_bk_gl_2 ,hm))) (Lsyl xBelowIdx ,(s ht))) (bitrd (Lsyl xBelowBound (mEqTrd (Lsyl p4cLc_k_size_1 ,hj) (mEqTrd (Lsyl p4cLc_k_size_2 ,hm) (Lsyl p4cLc_k_size_3 ,ht)))) (Lsyl xBelowIdx ,(s hq))))))
						(bitrd (Lsyl p4cLc_k_ins_2 ,hj)
							(bitrd (Lsyl p4cLc_k_ins_3 ,hm)
								(bitrd (Lsyl p4cLc_k_ins_4 ,ht) (Lsyl p4cLc_k_ins_5 ,hq))))))))
		(theorem F p4c_EAt ((L D class) (j M T q set) (E class))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> word_below (p4c_size L j M T) q -> p4c_ins L D j M T q E -> x_at (p4c_E L D) (p4c_idx L j M T q) = E"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 6 k))))
					(let* ((R (list 'iand (list 'iand (h 2) (h 3)) (list 'iand (h 4) (h 5)))))
						(let*
							((K '(Lsyl anr (Lsyl anr (Lsyl anr anr))))
								(eq (lambda (p) (list 'Lsyl '(bi2i mSetEq) p))))
							(let*
								((BODY (list 'mpbird (bkS_nApp 'p4cL_rowC (list (eq (list 'Lsyl 'anl (list 'Lsyl 'anr '(Lsyl anr anr)))) (eq '(Lsyl anl (Lsyl anr anr))) (eq '(Lsyl anl anr)) (eq 'anl))) (list 'Lsyl (list 'iand (list 'iand '(Lsyl anrr anl) (list 'Lsyl R '(Lsyl anl anl))) (list 'mpbird '(Lsyl p4cLc_k_ins_6 anr) (list 'Lsyl (h 6) '(Lsyl anl anl)))) K))))
								(let* ((INJ (bkS_nApp 'p4cL_idxInj (list (list 'Lsyl R 'anll) '(Lsyl anr (Lsyl anl anr)) '(mEqTrd (opsSym (Lsyl anrr anl)) (Lsyl anl (Lsyl anl anr))))))) (let* ((FWD (list '!! 'opsElim 'j1 (list '!! 'opsElim 'm1 (list '!! 'opsElim 't1 (list '!! 'opsElim 'q1 (list 'exp (list 'bkS_Tsyl3 'p4cL_insFun (list 'Lsyl 'p4cL_srcHeaps (list 'Lsyl (h 1) 'anll)) (list 'Lsyl 'anr (list 'mpbid (bkS_nApp 'p4cL_rowC (list (list 'opsSym (list 'Lsyl 'anll INJ)) (list 'opsSym (list 'Lsyl 'anlr INJ)) (list 'opsSym (list 'Lsyl 'anrl INJ)) (list 'opsSym (list 'Lsyl 'anrr INJ)))) 'anr)) (list 'Lsyl (h 6) 'anll))))))))) (with-dummies (aux1) (bkE 6 (list '!! 'opsUseNat 'i (list 'Lsyl 'anl (bkS_nApp 'p4c_idxLt (list (h 1) (h 2) (h 3) (h 4) (h 5)))) (list 'mEqTrd '(Lsyl x_atCong (opsSym anrr)) (list 'sylc 'bkS_nxatSet (list 'Lsyl 'p4cL_insSet (list 'anwl (h 6))) (list '!! 'iald 'c (list 'bitrd '(La1i (!! p4cL_Eat j1 m1 t1 q1)) (list 'bitrd '(Lsyl bior1 (Lsyl p4cL_idxNotSt anrr)) (list 'ibid FWD (list 'exp (list '!! 'put 'j1 (list 'exp (list '!! 'put 'm1 (list 'exp (list '!! 'put 't1 (list 'exp (list '!! 'put 'q1 (list 'exp BODY))))))))))))))))))))))))))
		(theorem F p4cL_notEndLt ((L D J class) (M set))
			#"p4c_blockOk L D J -> word_below (ms (bk_n L J)) M -> (bk_isOp (bk_node L J M mz) \/ bk_isEff (bk_node L J M mz)) \/ bk_isBr (bk_node L J M mz) -> paLT M (bk_n L J)"
			(with-dummies (aux1)
				'(exp @ exp @ Lmpd
					(mpbid (sylc bkS_TltSucc (word_belowNat anlr) (La1i pTheNat)) (Lsyl anr anlr)) @ eord
					(exp anr)
					(exp @ sylc bkL_endNot (Lsyl p4cL_endOkEnd (Lsyl p4cL_blkEnd an3l))
						(mpbid
							(oreqd
								(oreqd (Lsyl bkS_nisOpCong @ Lsyl bkS_nCongM anr) (Lsyl bkL_isEffCong @ Lsyl bkS_nCongM anr))
								(Lsyl bkL_isBrCong @ Lsyl bkS_nCongM anr)) (Lsyl anr anl))))))
		(theorem F p4cL_glNext ((L D J class) (M set))
			#"p4c_blockOk L D J -> word_below (ms (bk_n L J)) M -> paLT M (bk_n L J) -> paLT mz (bk_gl L J (ms M))"
			'(exp @ exp @ !! opsUseNat m (Lsyl pSuccNat (word_belowNat (Lsyl anr anl))) @ mpbid
				(Lsyl ordLtCongR (Lsyl bkLc_k_bk_gl_2 anrr)) @ Lsyl anl @ sylc p4cL_glEx an3l
				(iand anrl
					(mpbird (Lsyl word_ltCongL anrr)
						(sylc bkL_ltS (word_belowNat (Lsyl anlr anl)) (Lsyl anr anl))))))
		(theorem F p4cL_nextS ((L J M T class))
			#"pNat M -> T = mz -> bk_gl L J M = u1 -> p4c_idx L J M T (p4c_size L J M T) = p4c_idx L J (ms M) mz mz"
			(mm1-proof
				(let*
					((SZ
							'(mEqTrd (Lsyl p4cLc_k_ns_3 anr)
								(mEqTrd (La1i (ax_mp (Teqcom wrW_s0) p4cLc_k_ns_3)) (mEqTrd (La1i (bkS_sumSucc pZeroNat)) (mEqTrd (Taddeqd (La1i bkS_sumZero) (La1i (p4cL_szAt pZeroNat))) (Dadd01 (La1i p4cL_sizeNat))))))))
					(let*
						((EL
								'(mEqTrd (Taddeqd (mEqTrd (Lsyl p4cLc_k_ns_3 anlr) (La1i bkS_sumZero)) (Lsyl p4cLc_k_size_3 anlr)) (Dadd01 (La1i p4cL_sizeNat))))
							(ER
								`(mEqTrd (Taddeq2d (mEqTrd (Dadd02 (La1i bkS_sumNat)) (La1i bkS_sumZero))) (mEqTrd (Dadd02 (La1i bkS_sumNat)) (mEqTrd (Lsyl bkS_sumSucc anll) (Taddeq2d (mEqTrd (Lsyl p4cL_gszAt anll) ,SZ)))))))
						(with-dummies () (bkE 3 `(Taddeq2d (mEqTrd (Taddeq2d ,EL) (opsSym ,ER)))))))))
		(theorem F p4cL_nextT ((L J M T class))
			#"pNat T -> p4c_idx L J M T (p4c_size L J M T) = p4c_idx L J M (ms T) mz"
			'(Taddeq2d @ Taddeq2d @ opsSym @ mEqTrd (Dadd02 (La1i bkS_sumNat)) @ mEqTrd (Lsyl bkS_sumSucc Lid)
				(Taddeq2d (Lsyl p4cL_szAt Lid))))
		(theorem F p4c_idxNext ((L D class) (j M T set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> (bk_isOp (bk_node L j M T) \/ bk_isEff (bk_node L j M T)) -> p4c_idx L j M T (p4c_size L j M T) = p4c_idx L j (bk_fwM M T) (bk_fwT T) mz /\ ((pNat (bk_fwM M T) /\ paLT (bk_fwM M T) (ms (bk_n L j))) /\ (pNat (bk_fwT T) /\ paLT (bk_fwT T) (bk_gl L j (bk_fwM M T))))"
			(mm1-proof
				(let*
					((blk (list 'sylc 'p4cL_srcBlk (bkA 5 1) (bkA 5 2))) (wM (bkA 5 3)) (wT (bkA 5 4))
						(K (bkA 5 5)) (nM (list 'word_belowNat (bkA 5 3)))
						(nT (list 'word_belowNat (bkA 5 4))))
					(let*
						((FW
								(lambda (fwm fwt) (list 'opsSym (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_2 fwm) (list 'Lsyl 'p4cLc_k_idx_3 fwt)))))
							(B1
								(lambda (fwm lt) (list 'mpbird (list 'aneqd (list 'Lsyl 'bNatCong fwm) (list 'Lsyl 'word_ltCongL fwm)) lt)))
							(B2
								(lambda (fwm fwt lt) (list 'mpbird (list 'aneqd (list 'Lsyl 'bNatCong fwt) (list 'bitrd (list 'Lsyl 'word_ltCongL fwt) (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkLc_k_bk_gl_2 fwm)))) lt))))
						(let*
							((K0 (list 'mpbid (list 'oreqd (list 'Lsyl 'bkS_nisOpCong '(Lsyl bkLc_k_bk_node_3 anr)) (list 'Lsyl 'bkL_isEffCong '(Lsyl bkLc_k_bk_node_3 anr))) (bkL-lift K 1))))
							(let*
								((GL `(Lsyl bkL_glUniq (orld (iand (Lsyl bkL_opNotBr ,K0) (La1i mEqId))))) (MLT (list 'bkS_Tsyl3 'p4cL_notEndLt (bkL-lift blk 1) (bkL-lift wM 1) (list 'Lsyl 'orl K0))) (TP (list 'sylc 'ordNonzero (bkL-lift nT 1) 'anr)) (GLG '(Lsyl bkL_glUniq (Lsyl anl anr))) (FWM `(Lsyl wr_iteF ,(bkL-lift 'anr 3))))
								(with-dummies (aux1 aux2 aux3) (bkE 5 `(casesd (exp (iand (mEqTrd (bkS_Tsyl3 p4cL_nextS ,(bkL-lift nM 1) anr ,GL) ,(FW '(Lsyl wr_iteT anr) '(Lsyl wr_iteT anr))) (iand ,(B1 '(Lsyl wr_iteT anr) (list 'iand (list 'Lsyl 'pSuccNat (bkL-lift nM 1)) (list 'sylc 'bkL_ltS (bkL-lift nM 1) MLT))) ,(B2 '(Lsyl wr_iteT anr) '(Lsyl wr_iteT anr) (list 'iand '(La1i pZeroNat) (list 'bkS_Tsyl3 'p4cL_glNext (bkL-lift blk 1) (bkL-lift wM 1) MLT)))))) (exp (casesd (exp (!! opsUse g (Lsyl (!! eex x (!! eex b (!! eex c anr))) (bkS_Tsyl3 p4cL_grpBr ,(bkL-lift blk 2) ,(bkL-lift wM 2) anr)) (Lmpd (bkS_Tsyl3 p4cL_brAt (Lsyl anr anr) (mpbid (Lsyl xBelowBound ,GLG) ,(bkL-lift wT 3)) ,(bkL-lift TP 2)) (eord (exp (sylc bkL_endNot (Lsyl p4cL_endOkEnd (Lsyl anr anr)) (Lsyl orl ,(bkL-lift K 4)))) (exp (iand (mEqTrd (Lsyl p4cL_nextT ,(bkL-lift nT 4)) ,(FW FWM FWM)) (iand ,(B1 FWM (list 'iand (bkL-lift nM 4) (list 'Lsyl 'anr (bkL-lift wM 4)))) ,(B2 FWM FWM (list 'iand (list 'Lsyl 'pSuccNat (bkL-lift nT 4)) (list 'mpbird (list 'Lsyl 'ordLtCongR (bkL-lift GLG 1)) '(Lsyl anl anr))))))))))) (exp (sylc absurd (Lsyl anr anl) (sylc bkL_lt1 ,(bkL-lift nT 2) (mpbid (Lsyl ordLtCongR (Lsyl bkL_glUniq (orld (iand anr (La1i mEqId))))) (Lsyl anr ,(bkL-lift wT 2)))))))))))))))))
		(theorem F p4c_addrLt ((L D K class))
			#"p4c_ok L D -> pNat K -> paLT K (p4c_total L) -> paLT (pAdd (bk_addr K) bk_ten) (p4c_ca L mz) \/ pAdd (bk_addr K) bk_ten = p4c_ca L mz"
			(mm1-proof
				(let*
					((nK (list 'Lsyl (bkA 3 2) 'anl)) (nd '(Lsyl indNatCv (Lsyl anl anr)))
						(eqd '(Lsyl anr anr)))
					(let* ((nmK (list 'Lsyl 'pSuccNat nK)))
						(let*
							((E1 (list 'Lsyl 'bk_addrSucc nK))
								(E2 (list 'mEqTrd (list 'sylc 'bk_addrPlus nmK nd) (list 'mEqTrd (list 'Lsyl 'bkL_addrCong eqd) '(opsSym (mEqTrd (Taddeq2d (Dmul02 (La1i tu8))) (Dadd02 (La1i p4cL_caBase))))))))
							(refine
								(bkE 3 (list 'Lmpd (bkA 3 3) (list 'Lcom12 (list '!! 'eex 'd (list 'Lcom12 (list 'exp (list 'mpbird (list 'oreqd (list 'bitrd (list 'Lsyl 'word_ltCongL E1) (list 'Lsyl 'ordLtCongR (list 'opsSym E2))) (list 'Teqeqd E1 (list 'opsSym E2))) (list 'sylc 'bkL_addLe (list 'Lsyl 'bk_addrNat nmK) (list 'sylc 'pMulNat '(La1i bkL_tenNat) nd)))))))))))))))
		# Supported source whose one-past-end data address fits a disp32 operand
		(def F local p4c_layout ((L D class)) wff #"p4c_src L D /\ paLT (p4c_ca L (bk_ncells (p4_old D))) u80000000")
		(theorem F p4c_cellsN ((D class)) #"pNat (bk_ncells (p4_old D))"
			(with-dummies (aux1 aux2 aux3) '(pAddNat tu40 (pMulNat bkL_lenNat pTheNat))))
		# Where heap `R` is in memory: after the cells and the heaps before it
		(theorem F p4c_haAt ((L D R class)) #"p4c_ha L D R = pAdd (p4c_ca L (bk_ncells (p4_old D))) (p4_prefix D R)"
			(let*
				((base '(mEqTrd (La1i bkI_base) (Daddass (La1i tu400000) (La1i x_elf78Nat) (La1i bkL_tenNat))))
					(hdr '(La1i (pAddNat x_elf78Nat bkL_tenNat))) (slots '(La1i (pMulNat bkL_tenNat p4cL_totalNat)))
					(cells '(La1i (pMulNat tu8 p4c_cellsN))) (hs '(La1i bkS_sumNat))
					(ca
						`(mEqTrd (Lsyl Taddeq1 @ mEqTrd (Lsyl Taddeq1 ,base) (Daddass (La1i tu400000) ,hdr ,slots)) @ mEqTrd
							(Daddass (La1i tu400000) (sylc pAddNat ,hdr ,slots) ,cells) (Taddeq2d (Daddass ,hdr ,slots ,cells)))))
				`(ax_mp tru @ opsSym @ mEqTrd (Lsyl Taddeq1 ,ca) @ mEqTrd
					(Daddass (La1i tu400000) (sylc pAddNat ,hdr (sylc pAddNat ,slots ,cells)) ,hs)
					(Taddeq2d (Daddass ,hdr (sylc pAddNat ,slots ,cells) ,hs)))))
		(theorem F p4c_okLayout ((L D class)) #"p4c_ok L D -> p4c_layout L D"
			(let ((ca '(La1i (pAddNat p4cL_caBase (pMulNat tu8 p4c_cellsN)))))
				`(iand anl @ bkS_Tsyl3 bkL_leLt ,ca (sylc bkL_addLe ,ca (La1i bkS_sumNat))
					(mpbid (La1i (ax_mp p4c_haAt word_ltCongL)) anrl))))
		(theorem F p4c_caLt ((L D C class))
			#"p4c_layout L D -> pNat C -> paLT C (bk_ncells (p4_old D)) -> paLT (pAdd (p4c_ca L C) u8) u80000000"
			(mm1-proof
				(let*
					((nC (list 'Lsyl (bkA 3 2) 'anl)) (src (list 'Lsyl 'anl (list 'Lsyl (bkA 3 1) 'anl)))
						(bnd (list 'Lsyl 'anr (list 'Lsyl (bkA 3 1) 'anl)))
						(nd '(Lsyl indNatCv (Lsyl anl anr))) (eqd '(Lsyl anr anr)))
					(let* ((nmC (list 'Lsyl 'pSuccNat nC)))
						(let*
							((E1 (list 'mEqTrd '(Taddeq2d (opsSym (mEqTrd (Tmuleq2d (La1i (Teqcom wrW_s0))) (Dmul12 (La1i tu8))))) (list 'mEqTrd (list 'bkS_Tsyl3 'p4c_caPlus src nC '(La1i tu1)) (list 'Lsyl 'p4cL_caCong (list 'bkS_nadd1 nC)))))
								(E2 (list 'mEqTrd (list 'bkS_Tsyl3 'p4c_caPlus src nmC nd) (list 'Lsyl 'p4cL_caCong eqd))))
							(refine
								(bkE 3 (list 'Lmpd (bkA 3 3) (list 'Lcom12 (list '!! 'eex 'd (list 'Lcom12 (list 'exp (list 'mpbird (list 'Lsyl 'word_ltCongL E1) (list 'bkS_Tsyl3 'bkL_leLt (list 'sylc 'p4c_caNat src nmC) (list 'mpbid (list 'oreqd (list 'Lsyl 'ordLtCongR E2) (list 'Lsyl 'Teqeq2 E2)) (list 'sylc 'bkL_addLe (list 'sylc 'p4c_caNat src nmC) (list 'sylc 'pMulNat '(La1i tu8) nd))) bnd))))))))))))))))
