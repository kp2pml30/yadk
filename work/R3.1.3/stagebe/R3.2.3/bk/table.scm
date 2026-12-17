# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/table.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk table)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk inv) F) R3.1.3/stagebe/R3.2.3/bk/inv:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk sNode) F) R3.1.3/stagebe/R3.2.3/bk/sNode:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk bkLcong) F) R3.1.3/stagebe/R3.2.3/bk/bkLcong:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk encM) F) R3.1.3/stagebe/R3.2.3/bk/encM:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 stage R2.3.2b yair irData) ir_numNe ir_numSet)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-app sem-subst sem-unfold sem-unfold-from)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat bkM-ne bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-c bkLc-cong bkLc-lemma)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-tab) bkLcong:)
		(only (R3.1.3 stagebe R3.2.3 bk encM) bkMe-abs bkMe-bel bkMe-e2 bkMe-e3 bkMe-e4 bkMe-movI bkMp)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE bkS_nApp bkS_nD1 bkS_nD2))
	(export F bkLc-tab bkL-T bkL-n3 bkL-nOp bkL-nEf bkL-nEx bkL-nJm bkL-nBr bkL-flip bkL-PS bkL-v bkL-tG2 bkL-tAS bkL-tLT bkL-noLt bkL-tEQ bkL-tGET bkL-tGETa bkL-tImm bkL-neg bkL-up bkL-lift bkL-s2 bkL-okT bkL-encOk bkL-ow bkL-mem bkL-irs bkL-nm bkL-set bkL-tu bkL-val bkL-other bkL-other%m bkL-eqv bkL-check bkL-qc bkL-nz bkL-jq bkL-lift3 bkL-leaf bkL-dc bkL-bvs bkL-pre)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/table"))
		# bkLcong's lemma table, and the 2 entries this file adds
		(define bkLc-tab bkLcong:bkLc-tab)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/inv:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/sNode:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/bkLcong:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/encM:F)
		# Addresses
		(theorem F bkL_tenNat () #"pNat bk_ten"
			'(mpbi (bNatCong wrW_s9) (pSuccNat (gd1 tu4))))
		(theorem F bkL_baseNat () #"pNat bk_base"
			'(wr_ripNat tu1))
		(theorem F bkL_totalNat ((L class)) #"pNat (bk_total L)"
			'bkS_sumNat)
		(theorem F pub bk_addrNat ((K class)) #"pNat K -> pNat (bk_addr K)"
			'(sylc pAddNat (La1i bkL_baseNat) (sylc pMulNat (La1i bkL_tenNat) Lid)))
		(theorem F pub bk_addrSucc ((K class)) #"pNat K -> pAdd (bk_addr K) bk_ten = bk_addr (ms K)"
			'(mEqTrd (Daddass (La1i bkL_baseNat) (sylc pMulNat (La1i bkL_tenNat) Lid) (La1i bkL_tenNat))
				(Taddeq2d (opsSym (sylc pMulS (La1i bkL_tenNat) Lid)))))
		(theorem F pub bk_addrPlus ((K N class))
			#"pNat K -> pNat N -> pAdd (bk_addr K) (pMul bk_ten N) = bk_addr (pAdd K N)"
			'(exp @ mEqTrd
				(Daddass (La1i bkL_baseNat) (sylc pMulNat (La1i bkL_tenNat) anl)
					(sylc pMulNat (La1i bkL_tenNat) anr))
				(Taddeq2d (opsSym (Dmuladd (La1i bkL_tenNat) anl anr)))))
		(theorem F bkL_caBase ((L class)) #"pNat (bk_addr (bk_total L))"
			'(bk_addrNat bkL_totalNat))
		(theorem F pub bk_caNat ((L D C class)) #"bk_src L D -> pNat C -> pNat (bk_ca L C)"
			'(exp @ sylc pAddNat (La1i bkL_caBase) (sylc pMulNat (La1i tu8) anr)))
		(theorem F pub bk_caPlus ((L D C N class))
			#"bk_src L D -> pNat C -> pNat N -> pAdd (bk_ca L C) (pMul u8 N) = bk_ca L (pAdd C N)"
			'(exp @ exp @ mEqTrd
				(Daddass (La1i bkL_caBase) (sylc pMulNat (La1i tu8) anlr) (sylc pMulNat (La1i tu8) anr))
				(Taddeq2d (opsSym (Dmuladd (La1i tu8) anlr anr)))))
		(theorem F bkL_caCong ((L C C2 class)) #"C = C2 -> bk_ca L C = bk_ca L C2"
			'(Taddeq2d (Tmuleq2d Lid)))
		(theorem F pub bk_xaCell ((L N I S class))
			#"pNat I -> pNat S -> pAdd (pAdd S I) u1 = N -> bk_xa L N (bk_num I) = bk_ca L S"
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
								(with-dummies (aux1) (bkE 3 (list 'Lsyl 'bkL_caCong (list 'sylc '(bkS_Tthe (!! exeqd n (aneq2d (aneq2d (Lsyl Teqeq1 (Lsyl Taddeq1 (Lsyl Taddeq1 (bi2i mSetEq)))))))) nS (list '!! 'iald 'y (list 'exp (list 'ibid (list 'Lcom12 (list '!! 'eex 'n (list 'Lcom12 (list 'exp (bkS_nApp 'bkS_ncan (list '(Lsyl indNatCv anlr) (G2 nS) (G2 nI) YI)))))) (list 'exp (list '!! 'opsUseNat 'i (list 'Lsyl nI 'anll) (list '!! 'put 'n (list 'exp (list 'iand '(mpbird (Lsyl bFin anl) (Lsyl anl (Lsyl anr anr))) (list 'iand (list 'opsSym (list 'Lsyl 'bkS_NnumCong NIe)) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Taddeqd '(Lsyl anr (Lsyl anl anr)) NIe)) (G4 eq)))))))))))))))))))))
		(theorem F pub bk_bsZero ((L class)) #"bk_bs L mz = mz"
			'bkS_sumZero)
		(theorem F pub bk_idxPlus ((L D class) (j M T set) (Q N class))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> pNat Q -> pNat N -> bk_idx L j M T (pAdd Q N) = pAdd (bk_idx L j M T Q) N"
			(let* ((nQ (bkA 6 5)) (nN (bkA 6 6)) (S '(La1i bkS_sumNat)))
				(let* ((nX (list 'sylc 'pAddNat S (list 'sylc 'pAddNat S nQ))))
					(bkE 6
						(list 'opsSym
							(list 'mEqTrd (list 'Daddass S nX nN)
								(list 'Taddeq2d (list 'mEqTrd (list 'Daddass S (list 'sylc 'pAddNat S nQ) nN) (list 'Taddeq2d (list 'Daddass S nQ nN))))))))))
		# Slot counts: `bk_size` by the kind of the node
		(def F local bkL_szf ((f n set) (dummy e h l s v set)) wff
			#"((((E. l f = ir_fConst1 l \/ E. l f = ir_fConst64 l) \/ (E. v E. s f = ir_fAddr v s \/ E. h E. e f = ir_fTable h e)) /\ n = u2 \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ n = u4) \/ f = ir_fEq64 /\ n = Tb1 (Tb1 u1)) \/ E. e f = ir_fGet e /\ n = Tb1 u4 \/ (f = ir_fLtU64 /\ n = bk_ltN)")
		(def F local bkL_szB ((L J M T class) (n set) (dummy a f k x set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_op f a k /\ bkL_szf f n) \/ bk_isEff (bk_node L J M T) /\ n = Tb1 u4 \/ E. x (bk_node L J M T = ir_exit x /\ n = Tb1 u1) \/ E. x E. a (bk_node L J M T = ir_jmp x a /\ n = pAdd (pMul u4 (bk_len a)) u2) \/ bk_isBr (bk_node L J M T) /\ n = Tb0 (Tb1 u1)")
		(define bkL-T '(Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F bkL_szfCf ((f g n set)) #"f =s g -> (bkL_szf f n <-> bkL_szf g n)"
			`(oreqd
				(oreqd
					(oreqd
						(oreqd
							(aneq1d @ oreqd (oreqd (!! exeqd aux1 ,bkL-T) (exeqd ,bkL-T)) (oreqd (!! exeqd aux2 @ !! exeqd aux3 ,bkL-T) (!! exeqd aux4 @ !! exeqd aux5 ,bkL-T)))
							(aneq1d @ oreqd ,bkL-T ,bkL-T)) (aneq1d ,bkL-T)) (aneq1d @ exeqd ,bkL-T))
				(aneq1d ,bkL-T)))
		(theorem F bkL_szfCn ((f n y set)) #"n =s y -> (bkL_szf f n <-> bkL_szf f y)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				`(oreqd
					(oreqd (oreqd (oreqd (aneq2d ,bkL-T) (aneq2d ,bkL-T)) (aneq2d ,bkL-T)) (aneq2d ,bkL-T))
					(aneq2d ,bkL-T))))
		(theorem F bkL_szBc ((L J M T class) (n y set)) #"n =s y -> (bkL_szB L J M T n <-> bkL_szB L J M T y)"
			`(oreqd
				(oreqd
					(oreqd
						(oreqd (!! exeqd f @ !! exeqd a @ !! exeqd k @ aneq2d bkL_szfCn) (aneq2d ,bkL-T))
						(!! exeqd x @ aneq2d ,bkL-T)) (!! exeqd x @ !! exeqd a @ aneq2d ,bkL-T))
				(aneq2d ,bkL-T)))
		(theorem F bkL_szThe ((L J M T V class) (bound y set))
			#"pNat V -> A. y (finiteNat y -> (bkL_szB L J M T y <-> y = V)) -> bk_size L J M T = V"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) '(bkS_Tthe bkL_szBc)))
		(theorem F bkL_lenCong ((A B class)) #"A = B -> bk_len A = bk_len B"
			'(Lsyl wrCode_theCong @ !! mAbsCond n @ aneq2d @ !! exeqd l @ aneq1d @ !! exeqd z @ !! exeqd j
				@ aneq1d @ aneq1d Teqeq2))
		(theorem F bkL_jszC ((A B class))
			#"A = B -> pAdd (pMul u4 (bk_len A)) u2 = pAdd (pMul u4 (bk_len B)) u2"
			'(Lsyl Taddeq1 @ Lsyl Tmuleq2 bkL_lenCong))
		(theorem F bkL_isEffI ((T class) (f a k set)) #"T = ir_eff f a k -> bk_isEff T"
			'(!! put f2 @ exp @ !! put a2 @ exp @ !! put k2 @ exp @ mEqTrd (Lsyl anr @ Lsyl anr anr) @
				bkS_n3Eq (Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anl @ Lsyl anr anr)
				(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anl anr) (Lsyl (bi2i mSetEq) @ Lsyl eqcom anl)))
		(theorem F bkL_isBrI ((T class) (f a k set)) #"T = ir_br f a k -> bk_isBr T"
			'(!! put f2 @ exp @ !! put a2 @ exp @ !! put k2 @ exp @ mEqTrd (Lsyl anr @ Lsyl anr anr) @
				bkS_n3Eq (Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anl @ Lsyl anr anr)
				(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anl anr) (Lsyl (bi2i mSetEq) @ Lsyl eqcom anl)))
		# `T = X` refutes each other node shape: `(bkL-n3 ne)` the op/eff/br forms, `bkL-n1` exit, `bkL-n2` jump
		(define (bkL-n3 ne) (list 'nexd (list 'nexd (list 'nexd (list 'bkS_nNe ne)))))
		(define (bkL-nOp ne) (list 'nexd (list 'nexd (list 'nexd (list 'sem_nanl (list 'bkS_nNe ne))))))
		(define (bkL-nEf ne) (list 'sem_nanl (bkL-n3 ne)))
		(define (bkL-nEx ne) (list 'nexd (list 'sem_nanl (list 'bkS_nNe ne))))
		(define (bkL-nJm ne) (list 'nexd (list 'nexd (list 'sem_nanl (list 'bkS_nNe ne)))))
		(define (bkL-nBr ne) (list 'sem_nanl (bkL-n3 ne)))
		(define (bkL-flip ne) (list 'mt 'ir_eqcom ne))
		(theorem F bkL_szO ((L J M T class) (f0 a0 k0 y set))
			#"bk_node L J M T = ir_op f0 a0 k0 -> (bkL_szB L J M T y <-> bkL_szf f0 y)"
			(mm1-proof
				(let*
					((FF '(Lsyl anl (Lsyl anl (Lsyl sem_injO (sylc ir_eqtr3 anl anrl)))))
						(ff% '(Lsyl anl (Lsyl anr anr))) (B '(Lsyl anr (Lsyl anr anr))))
					(let* ((E (lambda (p) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom p)))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
							`(bitrd (sem_orF ,(bkL-nBr 'sem_neOB))
								(bitrd (sem_orF ,(bkL-nJm 'sem_neOJ)) (bitrd (sem_orF ,(bkL-nEx 'sem_neOX)) (bitrd (sem_orF ,(bkL-nEf 'sem_neOE)) (ibid (Lcom12 (!! eex f (!! eex a (!! eex k (Lcom12 (exp (mpbid (Lsyl bkL_szfCf ,FF) anrr))))))) (exp (!! put f (exp (!! put a (exp (!! put k (exp (iand (mEqTrd (Lsyl anl ,B) (bkS_n3Eq ,(E ff%) ,(E '(Lsyl anl anr)) ,(E 'anl))) (mpbird (Lsyl bkL_szfCf ,ff%) (Lsyl anr ,B))))))))))))))))))))
		(theorem F bkL_szE ((L J M T class) (f0 a0 k0 y set))
			#"bk_node L J M T = ir_eff f0 a0 k0 -> (bkL_szB L J M T y <-> y = Tb1 u4)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				`(bitrd (sem_orF ,(bkL-nBr 'sem_neEB)) @ bitrd (sem_orF ,(bkL-nJm 'sem_neEJ)) @ bitrd
					(sem_orF ,(bkL-nEx 'sem_neEX)) @ bitrd (sem_orFl ,(bkL-nOp (bkL-flip 'sem_neOE)))
					(sem_anTl bkL_isEffI))))
		(theorem F bkL_szX ((L J M T class) (x0 y set))
			#"bk_node L J M T = ir_exit x0 -> (bkL_szB L J M T y <-> y = Tb1 u1)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
				`(bitrd (sem_orF ,(bkL-nBr (bkL-flip 'sem_neBX))) @ bitrd
					(sem_orF ,(bkL-nJm (bkL-flip 'sem_neJX))) @ bitrd
					(sem_orFl (sem_orN ,(bkL-nOp (bkL-flip 'sem_neOX)) ,(bkL-nEf (bkL-flip 'sem_neEX)))) @
					ibid (Lcom12 @ !! eex x @ Lcom12 @ exp anrr)
					(exp @ !! put x @ exp @ iand
						(mEqTrd (Lsyl anl anr)
							(sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))
						(Lsyl anr anr)))))
		(theorem F bkL_szJ ((L J M T class) (x0 a0 y set))
			#"bk_node L J M T = ir_jmp x0 a0 -> (bkL_szB L J M T y <-> y = pAdd (pMul u4 (bk_len a0)) u2)"
			(mm1-proof
				(let* ((LC 'bkL_jszC))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
						`(bitrd (sem_orF ,(bkL-nBr (bkL-flip 'sem_neBJ)))
							(bitrd
								(sem_orFl (sem_orN (sem_orN ,(bkL-nOp (bkL-flip 'sem_neOJ)) ,(bkL-nEf (bkL-flip 'sem_neEJ))) ,(bkL-nEx 'sem_neJX)))
								(ibid (Lcom12 (!! eex x (!! eex a (Lcom12 (exp (mEqTrd anrr (Lsyl ,LC (Lsyl (bi2i mSetEq) (Lsyl anr (Lsyl sem_injJ (sylc ir_eqtr3 anl anrl))))))))))) (exp (!! put x (exp (!! put a (exp (iand (mEqTrd (Lsyl anl (Lsyl anr anr)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl (bi2i mSetEq) (Lsyl eqcom (Lsyl anl anr))) (Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))) (mEqTrd (Lsyl anr (Lsyl anr anr)) (Lsyl ,LC (Lsyl (bi2i mSetEq) (Lsyl eqcom anl)))))))))))))))))
		(theorem F bkL_szBr ((L J M T class) (x0 b0 c0 y set))
			#"bk_node L J M T = ir_br x0 b0 c0 -> (bkL_szB L J M T y <-> y = Tb0 (Tb1 u1))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				`(bitrd
					(sem_orFl
						(sem_orN
							(sem_orN (sem_orN ,(bkL-nOp (bkL-flip 'sem_neOB)) ,(bkL-nEf (bkL-flip 'sem_neEB)))
								,(bkL-nEx 'sem_neBX)) ,(bkL-nJm 'sem_neBJ))) (sem_anTl bkL_isBrI))))
		(theorem F pub bk_sizeSet ((L J M T class) (f a k set))
			#"bk_node L J M T = ir_eff f a k -> bk_size L J M T = Tb1 u4"
			'(sylc bkL_szThe (La1i (gd1 tu4)) (!! iald y @ a1d bkL_szE)))
		(theorem F pub bk_sizeExit ((L J M T class) (x set))
			#"bk_node L J M T = ir_exit x -> bk_size L J M T = Tb1 u1"
			'(sylc bkL_szThe (La1i (gd1 tu1)) (!! iald y @ a1d bkL_szX)))
		(theorem F pub bk_sizeJmp ((L J M T class) (x a set))
			#"bk_node L J M T = ir_jmp x a -> bk_size L J M T = pAdd (pMul u4 (bk_len a)) u2"
			(with-dummies (aux1 aux2) '(sylc bkL_szThe (La1i (pAddNat (pMulNat tu4 pTheNat) tu2)) (!! iald y @ a1d bkL_szJ))))
		(theorem F pub bk_sizeBr ((L J M T class) (x b c set))
			#"bk_node L J M T = ir_br x b c -> bk_size L J M T = Tb0 (Tb1 u1)"
			'(sylc bkL_szThe (La1i (gd0 (gd1 tu1))) (!! iald y @ a1d bkL_szBr)))
		# Operation heads as trees (see `bkS_nTree`); `(bkL-neg tA tB)` proves `A f -> ~ B f` for heads of distinct tags
		(define bkL-PS '(ir_pairIsSet ir_setIsSet ir_setIsSet))
		(define (bkL-v x s) (string->symbol (string-append x s)))
		(define (bkL-tG2 s)
			(list 'or
				(list 'or (list 'ex (bkL-v "l" s) '(atom 0 ir_setIsSet))
					(list 'ex (bkL-v "l" s) '(atom 1 ir_setIsSet)))
				(list 'or (list 'ex (bkL-v "v" s) (list 'ex (bkL-v "s" s) (list 'atom 8 bkL-PS)))
					(list 'ex (bkL-v "h" s) (list 'ex (bkL-v "e" s) (list 'atom 10 bkL-PS))))))
		(define bkL-tAS '(or (atom 3 ir_czIsSet) (atom 4 ir_czIsSet)))
		(define bkL-tLT '(atom 11 ir_czIsSet))
		(define-values (bkL-noLt bkL-tEQ bkL-tGET bkL-tGETa bkL-tImm bkL-neg)
			(letrec
				((bkL-noLt (lambda (t) (list 'sem_orF (list 'sem_nanl (bkL-neg t bkL-tLT)))))
					(bkL-tEQ '(atom 2 ir_czIsSet))
					(bkL-tGET (lambda (s) (list 'ex (bkL-v "e" s) '(atom 7 ir_setIsSet))))
					(bkL-tGETa '(atom 7 ir_setIsSet))
					(bkL-tImm
						(list 'or
							(list 'or (list 'ex 'l '(and (or (atom 0 ir_setIsSet) (atom 1 ir_setIsSet))))
								(list 'ex 'v (list 'ex 's (list 'and (list 'atom 8 bkL-PS)))))
							(list 'ex 'h (list 'ex 'e (list 'and (list 'atom 10 bkL-PS))))))
					(bkL-neg
						(lambda (tA tB)
							(list 'mtd '(La1i (notnot1 tru))
								(list 'exp (list 'Lmpd '(La1i mEqId) (list 'imp (bkS_nD1 tA (lambda (n1 s1) (bkS_nD2 tB (lambda (n2 s2) (list 'bkS_nCl (list 'ir_pairNe1 (ir_numSet n1) s1 (ir_numSet n2) s2 (ir_numNe n1 n2))))))))))))))
				(values bkL-noLt bkL-tEQ bkL-tGET bkL-tGETa bkL-tImm bkL-neg)))
		(theorem F bkL_immG2 ((L D V class) (f set) (bound l v s h e set))
			#"bk_immV L D f V -> (E. l f = ir_fConst1 l \/ E. l f = ir_fConst64 l) \/ (E. v E. s f = ir_fAddr v s \/ E. h E. e f = ir_fTable h e)"
			(mm1-proof
				(let* ((E (lambda (p) (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'eqcom p)))))
					(let*
						((P1 (list 'exp (list 'mEqTrd 'anr (list 'sylc 'ir_pairEq '(La1i mEqId) (E 'anl)))))
							(P2
								(list 'exp (list 'mEqTrd '(Lsyl anr anr) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (E '(Lsyl anl anr)) (E 'anl)))))))
						(refine
							`(eori
								(eori (!! eex l0 (Lsyl (eori (Lsyl (Lsyl orl orl) (!! put l ,P1)) (Lsyl (Lsyl orl orr) (!! put l ,P1))) anl)) (!! eex v0 (!! eex s0 (Lsyl (Lsyl orr orl) (Lsyl (!! put v (exp (!! put s ,P2))) anl)))))
								(!! eex h0 (!! eex e0 (Lsyl (Lsyl orr orr) (Lsyl (!! put h (exp (!! put e ,P2))) anl))))))))))
		(theorem F bkL_fImm ((L D V class) (f y set)) #"bk_immV L D f V -> (bkL_szf f y <-> y = u2)"
			(list 'bitrd (bkL-noLt bkL-tImm)
				(list 'bitrd (list 'sem_orF (list 'sem_nanl (bkL-neg bkL-tImm (bkL-tGET "2"))))
					(list 'bitrd (list 'sem_orF (list 'sem_nanl (bkL-neg bkL-tImm bkL-tEQ)))
						(list 'bitrd (list 'sem_orF (list 'sem_nanl (bkL-neg bkL-tImm bkL-tAS)))
							'(sem_anTl (!! bkL_immG2 aux1 aux2 aux3 aux4)))))))
		(theorem F bkL_fAS ((f y set)) #"(f = ir_fAdd64 \/ f = ir_fSub64) -> (bkL_szf f y <-> y = u4)"
			(list 'bitrd (bkL-noLt bkL-tAS)
				(list 'bitrd (list 'sem_orF (list 'sem_nanl (bkL-neg bkL-tAS (bkL-tGET "2"))))
					(list 'bitrd (list 'sem_orF (list 'sem_nanl (bkL-neg bkL-tAS bkL-tEQ)))
						(list 'bitrd (list 'sem_orFl (list 'sem_nanl (bkL-neg bkL-tAS (bkL-tG2 "2"))))
							'(sem_anTl Lid))))))
		(theorem F bkL_fEq ((f y set)) #"f = ir_fEq64 -> (bkL_szf f y <-> y = Tb1 (Tb1 u1))"
			(list 'bitrd (bkL-noLt bkL-tEQ)
				(list 'bitrd (list 'sem_orF (list 'sem_nanl (bkL-neg bkL-tEQ (bkL-tGET "2"))))
					(list 'bitrd
						(list 'sem_orFl
							(list 'sem_orN (list 'sem_nanl (bkL-neg bkL-tEQ (bkL-tG2 "2"))) (list 'sem_nanl (bkL-neg bkL-tEQ bkL-tAS))))
						'(sem_anTl Lid)))))
		(theorem F bkL_fGet ((e f y set)) #"f = ir_fGet e -> (bkL_szf f y <-> y = Tb1 u4)"
			(list 'bitrd (bkL-noLt bkL-tGETa)
				(list 'bitrd
					(list 'sem_orFl
						(list 'sem_orN
							(list 'sem_orN (list 'sem_nanl (bkL-neg bkL-tGETa (bkL-tG2 "2"))) (list 'sem_nanl (bkL-neg bkL-tGETa bkL-tAS)))
							(list 'sem_nanl (bkL-neg bkL-tGETa bkL-tEQ))))
					'(sem_anTl
						(!! put e2
							(exp (mEqTrd anr (sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))))))))
		(theorem F pub bk_sizeImm ((L D J M T V class) (f a k set))
			#"bk_node L J M T = ir_op f a k -> bk_immV L D f V -> bk_size L J M T = u2"
			'(exp @ sylc bkL_szThe (La1i tu2)
				(!! iald y @ a1d @ bitrd (Lsyl bkL_szO anl) (Lsyl bkL_fImm anr))))
		(theorem F pub bk_sizeAS ((L J M T class) (f a k set))
			#"bk_node L J M T = ir_op f a k -> (f = ir_fAdd64 \/ f = ir_fSub64) -> bk_size L J M T = u4"
			'(exp @ sylc bkL_szThe (La1i tu4)
				(!! iald y @ a1d @ bitrd (Lsyl bkL_szO anl) (Lsyl bkL_fAS anr))))
		(theorem F pub bk_sizeEq ((L J M T class) (a k set))
			#"bk_node L J M T = ir_op ir_fEq64 a k -> bk_size L J M T = Tb1 (Tb1 u1)"
			'(!! bkS_duse aux1 (ir_pairIsSet ir_n2IsSet ir_czIsSet) @ exp @ sylc bkL_szThe (La1i (gd1 (gd1 tu1)))
				@ !! iald y @ a1d @ bitrd
				(Lsyl bkL_szO @ mEqTrd anl (bkS_n3Eq (opsSym anr) (La1i mEqId) (La1i mEqId)))
				(Lsyl bkL_fEq anr)))
		(theorem F bkL_fLt ((f y set)) #"f = ir_fLtU64 -> (bkL_szf f y <-> y = bk_ltN)"
			(mm1-proof
				(let* ((no (lambda (t) (list 'sem_nanl (bkL-neg bkL-tLT t)))))
					(refine
						`(bitrd
							(sem_orFl
								(sem_orN (sem_orN (sem_orN ,(no (bkL-tG2 "2")) ,(no bkL-tAS)) ,(no bkL-tEQ)) ,(no (bkL-tGET "2"))))
							(sem_anTl Lid))))))
		(theorem F pub bk_sizeLt ((L J M T class) (a k set))
			#"bk_node L J M T = ir_op ir_fLtU64 a k -> bk_size L J M T = bk_ltN"
			`(!! bkS_duse aux1 (ir_pairIsSet ir_n11IsSet ir_czIsSet) @ exp @ sylc bkL_szThe (La1i ,(bkM-nat 14)) @
				!! iald y @ a1d @ bitrd
				(Lsyl bkL_szO @ mEqTrd anl (bkS_n3Eq (opsSym anr) (La1i mEqId) (La1i mEqId)))
				(Lsyl bkL_fLt anr)))
		(theorem F pub bk_sizeGet ((L J M T class) (e a k set))
			#"bk_node L J M T = ir_op (ir_fGet e) a k -> bk_size L J M T = Tb1 u4"
			'(!! bkS_duse aux1 (ir_pairIsSet ir_n7IsSet ir_setIsSet) @ exp @ sylc bkL_szThe (La1i (gd1 tu4)) @ !!
				iald y @ a1d @ bitrd
				(Lsyl bkL_szO @ mEqTrd anl (bkS_n3Eq (opsSym anr) (La1i mEqId) (La1i mEqId)))
				(Lsyl bkL_fGet anr)))
		# Group lengths: a terminator is no straight-line node or branch; the length of a group is unique (after C2's `xi_glUniq`)
		(theorem F bkL_isEffCong ((X Y class)) #"X = Y -> (bk_isEff X <-> bk_isEff Y)"
			'(!! exeqd f @ !! exeqd a @ !! exeqd k Teqeq1))
		(theorem F bkL_isBrCong ((X Y class)) #"X = Y -> (bk_isBr X <-> bk_isBr Y)"
			'(!! exeqd f @ !! exeqd a @ !! exeqd k Teqeq1))
		(theorem F bkL_isEndCong ((X Y class)) #"X = Y -> (bk_isEnd X <-> bk_isEnd Y)"
			'(oreqd (!! exeqd x @ !! exeqd a Teqeq1) (!! exeqd x Teqeq1)))
		(theorem F bkL_endNot ((T class) (P wff))
			#"bk_isEnd T -> ((bk_isOp T \/ bk_isEff T) \/ bk_isBr T) -> P"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
				(list 'exp
					(list 'sylc 'absurd
						(list 'Lsyl
							(list 'eori
								(list '!! 'eex 'x (list '!! 'eex 'a (list 'sem_orN (list 'sem_orN (bkL-n3 (bkL-flip 'sem_neOJ)) (bkL-n3 (bkL-flip 'sem_neEJ))) (bkL-n3 (bkL-flip 'sem_neBJ)))))
								(list '!! 'eex 'x (list 'sem_orN (list 'sem_orN (bkL-n3 (bkL-flip 'sem_neOX)) (bkL-n3 (bkL-flip 'sem_neEX))) (bkL-n3 (bkL-flip 'sem_neBX)))))
							'anl) 'anr))))
		(theorem F bkL_glenC ((L J M G G2 class)) #"G = G2 -> (bk_glen L J M G <-> bk_glen L J M G2)"
			'(oreqd (aneq2d Teqeq1)
				(aneq2d @ aneqd (aneqd bNatCong ordLtCongR)
					(aneqd (!! exeqd t @ aneq1d Teqeq2)
						(!! aleqd t @ imeqd xBelowBound (imeq2d @ oreq1d @ oreq1d Teqeq2))))))
		(def F local bkL_hf ((dummy n x set)) class #"{n | finiteNat n /\ A. x (x es. n -> finiteNat x)}")
		(theorem F bkL_hfAt ((n set) (bound x set))
			#"n ec. bkL_hf <-> finiteNat n /\ A. x (x es. n -> finiteNat x)"
			'(!! mBeta m @ aneqd finiteCEq (!! aleqd x @ imeq1d elemEq2)))
		(theorem F bkL_hfInd () #"zIndC bkL_hf"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i bkL_hfAt) @ iand finiteZero
					(!! iald x @ exp @ sylc absurd (Lsyl (!! eal x) anl) anr))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i bkL_hfAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i (!! bkL_hfAt aux1)) anl)) anr)
					(!! iald x @ exp @ Lmpd (mpbid (Lsyl (!! eal x) (Lsyl anr anl)) anr) @ eord
						(exp @ Lmpd anr
							(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i bkL_hfAt) (Lsyl anl (Lsyl anl anl))))))
						(exp @ mpbird (Lsyl finiteCEq anr)
							(Lsyl anl (Lsyl (bi1i (!! bkL_hfAt aux2)) (Lsyl anl (Lsyl anl anl)))))))))
		(theorem F bkL_finElem ((bound n x set)) #"finiteNat n -> x es. n -> finiteNat x"
			'(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i bkL_hfAt) (finiteInduction bkL_hfInd)))))
		(theorem F bkL_finPred ((bound t set) (Y class)) #"pNat Y -> ms t = Y -> finiteNat t"
			'(!! eex n @ exp @ sylc bkL_finElem (Lsyl anl anl)
				(Lsyl (bi1i mMember)
					(mpbid (Lsyl bCEval (mEqTrd anr (opsSym (Lsyl anr anl))))
						(La1i (mpbir mSuccBit (orr eqid)))))))
		(theorem F bkL_pos ((T Y class)) #"pNat T -> ms T = Y -> paLT u1 Y -> paLT mz T"
			'(exp @ exp @ Lmpd (Lsyl bkS_TzeroLe (Lsyl anl anl)) @ eord
				(exp @ sylc absurd (La1i (ordIrrefl (gd1 pZeroNat))) @ mpbid
					(Lsyl ordLtCongR @ mEqTrd (opsSym (Lsyl anr (Lsyl anl anl)))
						(mEqTrd (mSuccEqd (opsSym anr)) (La1i (Teqcom Tb10)))) (Lsyl anr anl)) (exp anr)))
		(theorem F bkL_glAt ((L J M G class) (y set) (bound t set))
			#"A. t (word_below G t -> paLT mz t -> ms t = G \/ bk_isOp (bk_node L J M t) \/ bk_isEff (bk_node L J M t)) -> word_below G y -> paLT mz y -> ms y = G \/ bk_isOp (bk_node L J M y) \/ bk_isEff (bk_node L J M y)"
			'(!! get t @ bi1d @ imeqd xBelowIdx @ imeqd (Lsyl ordLtCongR (bi2i mSetEq)) @ oreqd
				(oreqd (Lsyl Teqeq1 @ Lsyl Tsuceq (bi2i mSetEq))
					(Lsyl bkS_nisOpCong @ Lsyl bkS_nCongT (bi2i mSetEq)))
				(Lsyl bkL_isEffCong @ Lsyl bkS_nCongT (bi2i mSetEq))))
		(theorem F bkL_exEnd ((L J M Y class) (bound t t0 set))
			#"E. t (ms t = Y /\ bk_isEnd (bk_node L J M t)) -> E. t0 (ms t0 = Y /\ bk_isEnd (bk_node L J M t0))"
			'(!! eex t @ !! put t0 @ exp @ mpbid
				(aneqd (Lsyl Teqeq1 @ Lsyl Tsuceq @ Lsyl (bi2i mSetEq) (Lsyl eqcom anl))
					(Lsyl bkL_isEndCong @ Lsyl bkS_nCongT @ Lsyl (bi2i mSetEq) (Lsyl eqcom anl))) anr))
		(define (bkL-up p n) (if (= n 0) p (bkL-up (list 'Lsyl p 'anl) (- n 1))))
		(theorem F bkL_glLt ((L J M Y G class) (bound t set))
			#"(pNat Y /\ paLT u1 Y) /\ (E. t (ms t = Y /\ bk_isEnd (bk_node L J M t)) /\ A. t (word_below Y t -> paLT mz t -> ms t = Y \/ bk_isOp (bk_node L J M t) \/ bk_isEff (bk_node L J M t))) -> (pNat G /\ paLT u1 G) /\ (E. t (ms t = G /\ bk_isEnd (bk_node L J M t)) /\ A. t (word_below G t -> paLT mz t -> ms t = G \/ bk_isOp (bk_node L J M t) \/ bk_isEff (bk_node L J M t))) -> ~ paLT Y G"
			(mm1-proof
				(let*
					((mtY '(Lsyl anl anr)) (endT '(Lsyl anr anr))
						(nY '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))))
						(oY '(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl)))))
						(allG '(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anl anl))))) (yg '(Lsyl anr anl)))
					(let* ((finT (list 'sylc 'bkL_finPred nY mtY)))
						(let* ((nT (list 'Lsyl 'bNatCv finT)))
							(let*
								((tY (list 'mpbid (list 'Lsyl 'ordLtCongR mtY) (list 'Lsyl 'ordLtSuccSelf nT))))
								(let* ((tG (list 'Lmpd yg (list 'Lmpd tY (list 'Lsyl 'ordTrans nT))))) (let* ((pos (list 'Lmpd oY (list 'Lmpd mtY (list 'Lsyl 'bkL_pos nT))))) (let* ((disj (list 'Lmpd pos (list 'Lmpd (list 'iand finT tG) (list 'Lsyl 'bkL_glAt allG))))) (refine (list 'exp (list 'mtand '(La1i (notnot1 tru)) (list '!! 'opsUse 't0 '(Lsyl bkL_exEnd (Lsyl anl (Lsyl anr (Lsyl anl anl)))) (list 'Lmpd disj (list 'eord (list 'eord (list 'exp (list 'sylc 'absurd (list 'Lsyl 'ordIrrefl (bkL-up nY 1)) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'mEqTrd '(opsSym anr) (bkL-up mtY 1))) (bkL-up yg 1)))) (list 'exp (list 'sylc 'bkL_endNot (bkL-up endT 1) '(Lsyl orl (Lsyl orl anr))))) (list 'exp (list 'sylc 'bkL_endNot (bkL-up endT 1) '(Lsyl orl (Lsyl orr anr)))))))))))))))))))
		(theorem F bkL_glNat ((L J M G class)) #"bk_glen L J M G -> pNat G"
			(with-dummies (aux1)
				'(ax_mp tru @ eord (La1i @ mpbird (Lsyl bNatCong anr) (La1i (gd1 pZeroNat)))
					(La1i @ Lsyl anl (Lsyl anl anr)))))
		(theorem F bkL_glUniq ((L J M G class)) #"bk_glen L J M G -> bk_gl L J M = G"
			(mm1-proof
				(let* ((z1 '(Lsyl anr (Lsyl anr anl))) (z2 '(Lsyl anr anr)))
					(let*
						((tri
								(list 'Lmpd (list 'sylc 'bkS_Ttri (list 'Lsyl 'anl (list 'Lsyl 'anl z1)) (list 'Lsyl 'anl (list 'Lsyl 'anl z2))) (list 'eord (list 'eord '(exp anr) (list 'exp (list 'sylc 'absurd (list 'sylc 'bkL_glLt (bkL-up z2 1) (bkL-up z1 1)) 'anr))) (list 'exp (list 'sylc 'absurd (list 'sylc 'bkL_glLt (bkL-up z1 1) (bkL-up z2 1)) 'anr))))))
						(with-dummies (aux1 aux2 aux3)
							(list 'sylc '(bkS_Tthe (Lsyl bkL_glenC (bi2i mSetEq))) 'bkL_glNat
								(list '!! 'iald 'y (list 'exp (list 'ibid (list 'exp (list 'Lmpd '(Lsyl anl anl) (list 'eord (list 'exp (list 'Lmpd '(Lsyl anr anl) (list 'eord '(exp (mEqTrd (Lsyl anr anr) (opsSym (Lsyl anr (Lsyl anr anl))))) '(exp (sylc absurd (Lsyl anl (Lsyl anr anl)) (Lsyl anl anr)))))) (list 'exp (list 'Lmpd '(Lsyl anr anl) (list 'eord '(exp (sylc absurd (Lsyl anl anr) (Lsyl anl (Lsyl anr anl)))) (list 'exp tri))))))) '(exp (mpbird (Lsyl bkL_glenC anr) (Lsyl anl anl))))))))))))
		# The supported fragment: blocks, groups, branch positions
		(theorem F bkL_srcBlk ((L D class) (j set))
			#"bk_src L D -> word_below (bk_nb L) j -> bk_blockOk L D j"
			(with-dummies (aux1)
				'(Lsyl (!! get i @ bi1d @ imeqd xBelowIdx (Lsyl bkLc_k_bk_blockOk_2 (bi2i mSetEq)))
					(Lsyl anl anr))))
		(theorem F bkL_endOkEnd ((L J M T class)) #"bk_endOk L J M T -> bk_isEnd (bk_node L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) '(eori (Lsyl orr (!! eximi x anl)) (Lsyl orl (!! eximi x @ !! eximi a anl)))))
		(theorem F bkL_midNotBr ((L D J M T class)) #"bk_midOk L D J M T -> ~ bk_isBr (bk_node L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
				(list 'eori
					(list '!! 'eex 'f
						(list '!! 'eex 'a (list '!! 'eex 'k (list 'Lsyl (bkL-n3 'sem_neOB) 'anl))))
					(list '!! 'eex 'f
						(list '!! 'eex 'a (list '!! 'eex 'k (list 'Lsyl (bkL-n3 'sem_neEB) 'anl)))))))
		(theorem F bkL_brLt ((L D J class) (M set))
			#"bk_blockOk L D J -> word_below (ms (bk_n L J)) M -> bk_isBr (bk_node L J M mz) -> paLT M (bk_n L J)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				'(exp @ exp @ Lmpd
					(mpbid (sylc bkS_TltSucc (word_belowNat anlr) (La1i pTheNat)) (Lsyl anr anlr)) @ eord
					(exp anr)
					(exp @ sylc bkL_endNot (Lsyl bkL_endOkEnd (Lsyl anl @ Lsyl anr @ Lsyl anr an3l))
						(Lsyl orr @ mpbid (Lsyl bkL_isBrCong @ Lsyl bkS_nCongM anr) (Lsyl anr anl))))))
		(theorem F bkL_blkGrp ((L D J class) (m set))
			#"bk_blockOk L D J -> word_below (bk_n L J) m -> bk_grpOk L D J m"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(Lsyl (!! get i @ bi1d @ imeqd xBelowIdx (Lsyl bkLc_k_bk_grpOk_3 (bi2i mSetEq)))
					(Lsyl anr (Lsyl anr anr)))))
		(theorem F bkL_blkEnd ((L D J class)) #"bk_blockOk L D J -> bk_endOk L J (bk_n L J) mz"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) '(Lsyl anl (Lsyl anr anr))))
		(theorem F bkL_glenI ((L J M G class) (bound g set))
			#"pNat G -> bk_glen L J M G -> E. g bk_glen L J M g"
			'(exp @ !! opsUseNat h anl @ Lsyl
				(!! put g @ exp @ mpbird (Lsyl bkL_glenC (Lsyl (bi2i mSetEq) anl)) anr) @ mpbird
				(Lsyl bkL_glenC (Lsyl anr anr)) (Lsyl anr anl)))
		(theorem F bkL_glenEx ((L D J class) (M set) (bound g set))
			#"bk_blockOk L D J -> word_below (ms (bk_n L J)) M -> E. g bk_glen L J M g"
			(with-dummies (aux1 aux2)
				'(exp @ casesd
					(exp @ Lmpd
						(sylc bkL_blkGrp anll (iand (Lsyl anl anlr) (bkS_Tsyl3 bkL_brLt anll anlr anr))) @
						eord (exp @ sylc absurd (Lsyl bkL_midNotBr anr) (Lsyl anr anl))
						(exp @ Lsyl (!! eex x @ !! eex b @ !! eex c @ Lsyl (!! eximi g anl) anrr) anr))
					(exp @ sylc bkL_glenI (La1i tu1) (orld @ iand anr (La1i mEqId))))))
		(theorem F bkL_glPos ((L J M G class))
			#"bk_glen L J M G -> paLT mz G /\ (bk_isBr (bk_node L J M mz) -> paLT u1 G)"
			(with-dummies (aux1)
				'(eori
					(iand (mpbird (Lsyl ordLtCongR anr) (La1i bkS_nzLt1))
						(exp @ sylc absurd (Lsyl anl anl) anr))
					(iand (bkS_Tsyl3 ordTrans (La1i pZeroNat) (La1i bkS_nzLt1) (Lsyl anr (Lsyl anl anr)))
						(a1d (Lsyl anr (Lsyl anl anr)))))))
		(theorem F bkL_glEx ((L D J class) (M set))
			#"bk_blockOk L D J -> word_below (ms (bk_n L J)) M -> paLT mz (bk_gl L J M) /\ (bk_isBr (bk_node L J M mz) -> paLT u1 (bk_gl L J M))"
			'(exp @ !! opsUse g (sylc bkL_glenEx anl anr) @ mpbird
				(aneqd (Lsyl ordLtCongR @ Lsyl bkL_glUniq anr)
					(imeq2d @ Lsyl ordLtCongR @ Lsyl bkL_glUniq anr)) (Lsyl bkL_glPos anr)))
		# Node kinds: a group is a straight-line node, a branch with its then-arm, or the spine terminator
		(theorem F bkL_lt1 ((T class)) #"pNat T -> paLT T u1 -> T = mz"
			'(exp @ Lmpd
				(mpbid (sylc bkS_TltSucc anl (La1i pZeroNat))
					(mpbid (La1i (ax_mp (Teqcom wrW_s0) ordLtCongR)) anr)) @ eord
				(exp @ sylc absurd (Lsyl ordZeroLeast anll) anr) (exp anr)))
		(theorem F bkL_ltS ((A B class)) #"pNat A -> paLT A B -> paLT (ms A) (ms B)"
			'(exp @ Lmpd (sylc ordSuccBound anl anr) @ eord
				(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf (sylc bkS_nltNat anll anlr)))
				(exp @ word_cmpLtStep (Lsyl pSuccNat anll) anr)))
		(theorem F bkL_midKind ((L D J M T class))
			#"bk_midOk L D J M T -> bk_isOp (bk_node L J M T) \/ bk_isEff (bk_node L J M T)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
				'(eori (Lsyl orl @ !! eex f @ !! eex a @ !! eex k @ Lsyl bkS_isOpI anl)
					(Lsyl orr @ !! eex f @ !! eex a @ !! eex k @ Lsyl bkL_isEffI anl))))
		(theorem F bkL_grpBr ((L D J class) (M set) (bound x b c g t set))
			#"bk_blockOk L D J -> word_below (ms (bk_n L J)) M -> bk_isBr (bk_node L J M mz) -> E. x E. b E. c ((bk_node L J M mz = ir_br x b c /\ bk_arg L J M mz x (ir_tWord ir_w1)) /\ E. g (bk_glen L J M g /\ A. t (word_below g t -> paLT mz t -> (ms t = g /\ bk_endOk L J M t) \/ (paLT (ms t) g /\ bk_midOk L D J M t))))"
			'(exp @ exp @ Lmpd
				(sylc bkL_blkGrp anll (iand (Lsyl anl anlr) (bkS_Tsyl3 bkL_brLt anll anlr anr))) @ eord
				(exp @ sylc absurd (Lsyl bkL_midNotBr anr) (Lsyl anr anl))
				(exp @ Lsyl (!! eximi x @ !! eximi b @ !! eximi c @ iand anl anrr) anr)))
		(theorem F bkL_brAt ((L D J M G class) (T set) (bound t set))
			#"A. t (word_below G t -> paLT mz t -> (ms t = G /\ bk_endOk L J M t) \/ (paLT (ms t) G /\ bk_midOk L D J M t)) -> word_below G T -> paLT mz T -> (ms T = G /\ bk_endOk L J M T) \/ (paLT (ms T) G /\ bk_midOk L D J M T)"
			'(!! get t @ bi1d @ imeqd xBelowIdx @ imeqd (Lsyl ordLtCongR (bi2i mSetEq)) @ oreqd
				(aneqd (Lsyl Teqeq1 @ Lsyl Tsuceq (bi2i mSetEq)) (Lsyl bkLc_k_bk_endOk_3 (bi2i mSetEq)))
				(aneqd (Lsyl word_ltCongL @ Lsyl Tsuceq (bi2i mSetEq))
					(Lsyl bkLc_k_bk_midOk_4 (bi2i mSetEq)))))
		(theorem F bkL_kindZ ((L J class) (M T set) (bound x b c set))
			#"T = mz -> E. x E. b E. c (bk_node L J M mz = ir_br x b c /\ bk_arg L J M mz x (ir_tWord ir_w1)) -> E. x E. b E. c (bk_node L J M T = ir_br x b c /\ bk_arg L J M T x (ir_tWord ir_w1))"
			'(bi2d @ !! exeqd x @ !! exeqd b @ !! exeqd c @ aneqd (Lsyl Teqeq1 bkLc_k_bk_node_3)
				bkLc_k_bk_arg_3))
		(theorem F bkL_kindT ((L D J M G T class) (P wff))
			#"(ms T = G /\ bk_endOk L J M T) \/ (paLT (ms T) G /\ bk_midOk L D J M T) -> ((bk_midOk L D J M T /\ (bk_isOp (bk_node L J M T) \/ bk_isEff (bk_node L J M T))) \/ P) \/ (bk_endOk L J M T /\ bk_isEnd (bk_node L J M T))"
			'(eori (Lsyl orr (iand anr (Lsyl bkL_endOkEnd anr)))
				(Lsyl orl (Lsyl orl (iand anr (Lsyl bkL_midKind anr))))))
		(define (bkL-lift p n) (if (= n 0) p (list 'anwl (bkL-lift p (- n 1)))))
		(theorem F pub bk_kind ((L D class) (j M T set) (bound x b c set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> (bk_midOk L D j M T /\ (bk_isOp (bk_node L j M T) \/ bk_isEff (bk_node L j M T))) \/ (T = mz /\ E. x E. b E. c (bk_node L j M T = ir_br x b c /\ bk_arg L j M T x (ir_tWord ir_w1))) \/ (bk_endOk L j M T /\ bk_isEnd (bk_node L j M T))"
			(mm1-proof
				(let*
					((blk (list 'sylc 'bkL_srcBlk (bkA 4 1) (bkA 4 2))) (wM (bkA 4 3)) (wT (bkA 4 4))
						(nT (list 'word_belowNat (bkA 4 4))) (nM (list 'word_belowNat (bkA 4 3))))
					(let*
						((GB (list 'bkS_Tsyl3 'bkL_grpBr (bkL-lift blk 1) (bkL-lift wM 1) 'anr))
							(GL1 '(Lsyl bkL_glUniq (orld (iand anr (La1i mEqId))))))
						(let*
							((T0 (list 'sylc 'bkL_lt1 (bkL-lift nT 1) (list 'mpbid (list 'Lsyl 'ordLtCongR GL1) (list 'Lsyl 'anr (bkL-lift wT 1))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
								(bkE 4 `(casesd (exp (Lmpd (Lsyl bkS_TzeroLe ,(bkL-lift nT 1)) (eord (exp (Lsyl orl (Lsyl orr (iand (Lsyl Teqcom anr) (sylc bkL_kindZ (Lsyl Teqcom anr) (Lsyl (!! eximi x (!! eximi b (!! eximi c anl))) (anwl ,GB))))))) (exp (!! opsUse g (Lsyl (!! eex x (!! eex b (!! eex c anr))) (anwl ,GB)) (Lsyl bkL_kindT (bkS_Tsyl3 bkL_brAt (Lsyl anr anr) (mpbid (Lsyl xBelowBound (Lsyl bkL_glUniq (Lsyl anl anr))) ,(bkL-lift wT 3)) (Lsyl anr anl)))))))) (exp (Lmpd (mpbid (sylc bkS_TltSucc ,(bkL-lift nM 1) (La1i pTheNat)) (Lsyl anr ,(bkL-lift wM 1))) (eord (exp (Lmpd (sylc bkL_blkGrp ,(bkL-lift blk 2) (iand (Lsyl anl ,(bkL-lift wM 2)) anr)) (eord (exp (Lsyl orl (Lsyl orl (iand (mpbird (Lsyl bkLc_k_bk_midOk_4 ,(bkL-lift T0 2)) anr) (Lsyl bkL_midKind (mpbird (Lsyl bkLc_k_bk_midOk_4 ,(bkL-lift T0 2)) anr)))))) (exp (sylc absurd (Lsyl anr anll) (Lsyl (!! eex x (!! eex b (!! eex c (Lsyl bkL_isBrI (Lsyl anl anl))))) anr)))))) (exp (Lsyl orr (iand (mpbird (bitrd (Lsyl bkLc_k_bk_endOk_2 anr) (Lsyl bkLc_k_bk_endOk_3 ,(bkL-lift T0 1))) (Lsyl bkL_blkEnd ,(bkL-lift blk 2))) (Lsyl bkL_endOkEnd (mpbird (bitrd (Lsyl bkLc_k_bk_endOk_2 anr) (Lsyl bkLc_k_bk_endOk_3 ,(bkL-lift T0 1))) (Lsyl bkL_blkEnd ,(bkL-lift blk 2))))))))))))))))))
		(theorem F pub bk_idxBr ((L D class) (j M set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> bk_isBr (bk_node L j M mz) -> paLT u1 (bk_gl L j M) /\ (paLT (ms M) (ms (bk_n L j)) /\ paLT mz (bk_gl L j (ms M)))"
			(mm1-proof
				(let*
					((blk (list 'sylc 'bkL_srcBlk (bkA 4 1) (bkA 4 2))) (wM (bkA 4 3)) (br (bkA 4 4))
						(nM (list 'word_belowNat (bkA 4 3))))
					(let* ((P2 (list 'sylc 'bkL_ltS nM (list 'bkS_Tsyl3 'bkL_brLt blk wM br))))
						(refine
							(bkE 4
								`(iand (Lmpd ,br (Lsyl anr (sylc bkL_glEx ,blk ,wM))) (iand ,P2 (!! opsUseNat m (Lsyl pSuccNat ,nM) (mpbid (Lsyl ordLtCongR (Lsyl bkLc_k_bk_gl_2 anrr)) (Lsyl anl (sylc bkL_glEx (anwl ,blk) (iand anrl (mpbird (Lsyl word_ltCongL anrr) (anwl ,P2)))))))))))))))
		# The size graphs at a natural, and their prefix sums below the totals
		(theorem F bkL_szAt ((L J M T class)) #"pNat T -> x_at (bk_szG L J M) T = bk_size L J M T"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				'(!! opsUseNat t Lid @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
					(La1i @ bkS_nxatSet (!! eximi e anr pTheNat) @ !! ax_gen c @ !! relationAt t2 s @ exp @
						Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl bkLc_k_bk_size_3 @ Lsyl (bi2i mSetEq) anl))
					(Lsyl bkLc_k_bk_size_3 anrr))))
		(theorem F bkL_gszAt ((L J M class)) #"pNat M -> x_at (bk_gszG L J) M = bk_gsz L J M"
			'(!! opsUseNat m Lid @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
				(La1i @ bkS_nxatSet (!! eximi e anr bkS_sumNat) @ !! ax_gen c @ !! relationAt m2 s @ exp @
					Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl bkLc_k_bk_gsz_2 @ Lsyl (bi2i mSetEq) anl))
				(Lsyl bkLc_k_bk_gsz_2 anrr)))
		(theorem F bkL_bszAt ((L J class)) #"pNat J -> x_at (bk_bszG L) J = bk_bsz L J"
			'(!! opsUseNat j Lid @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
				(La1i @ bkS_nxatSet (!! eximi e anr bkS_sumNat) @ !! ax_gen c @ !! relationAt j2 s @ exp @
					Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl bkLc_k_bk_bsz_1 @ Lsyl (bi2i mSetEq) anl))
				(Lsyl bkLc_k_bk_bsz_1 anrr)))
		(theorem F bkL_szH ((L J M N class) (bound i set))
			#"A. i (word_below N i -> pNat (x_at (bk_szG L J M) i))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) '(!! ax_gen i @ mpbird (Lsyl bNatCong (Lsyl bkL_szAt (word_belowNat Lid))) (La1i pTheNat))))
		(theorem F bkL_gszH ((L J N class) (bound i set))
			#"A. i (word_below N i -> pNat (x_at (bk_gszG L J) i))"
			'(!! ax_gen i @ mpbird (Lsyl bNatCong (Lsyl bkL_gszAt (word_belowNat Lid))) (La1i bkS_sumNat)))
		(theorem F bkL_bszH ((L N class) (bound i set)) #"A. i (word_below N i -> pNat (x_at (bk_bszG L) i))"
			'(!! ax_gen i @ mpbird (Lsyl bNatCong (Lsyl bkL_bszAt (word_belowNat Lid))) (La1i bkS_sumNat)))
		(theorem F pub bk_idxLt ((L D class) (j M T q set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> word_below (bk_size L j M T) q -> pNat (bk_idx L j M T q) /\ paLT (bk_idx L j M T q) (bk_total L)"
			(mm1-proof
				(let*
					((nat (lambda (k) (list 'word_belowNat (bkA 5 k))))
						(lt (lambda (k) (list 'Lsyl 'anr (bkA 5 k)))))
					(let*
						((S1
								(bkS_nApp 'bkS_sumLt (list '(La1i pTheNat) '(La1i bkL_szH) (nat 4) (lt 4) (nat 5) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_szAt (nat 4))) (lt 5))))))
						(let*
							((S2 (bkS_nApp 'bkS_sumLt (list '(La1i (pSuccNat pTheNat)) '(La1i bkL_gszH) (nat 3) (lt 3) '(La1i (bkS_TaddNat bkS_sumNat)) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_gszAt (nat 3))) S1)))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
								(bkE 5 (list 'iand '(La1i (bkS_TaddNat bkS_sumNat)) (bkS_nApp 'bkS_sumLt (list '(La1i pTheNat) '(La1i bkL_bszH) (nat 2) (lt 2) '(La1i (bkS_TaddNat bkS_sumNat)) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_bszAt (nat 2))) S2)))))))))))
		# Slot indexes are injective on node phases
		(theorem F bkL_in1 ((L J M class) (T q set))
			#"word_below (bk_gl L J M) T -> word_below (bk_size L J M T) q -> paLT (pAdd (bk_ns L J M T) q) (bk_gsz L J M)"
			(with-dummies (aux1 aux2)
				(bkE 2
					(bkS_nApp 'bkS_sumLt
						(list '(La1i pTheNat) '(La1i bkL_szH) '(word_belowNat anl) '(Lsyl anr anl)
							'(word_belowNat anr)
							'(mpbird (Lsyl ordLtCongR (Lsyl bkL_szAt (word_belowNat anl))) (Lsyl anr anr)))))))
		(theorem F bkL_in2 ((L J class) (M T q set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> word_below (bk_size L J M T) q -> paLT (pAdd (bk_gs L J M) (pAdd (bk_ns L J M T) q)) (bk_bsz L J)"
			(with-dummies (aux1 aux2)
				(bkE 3
					(bkS_nApp 'bkS_sumLt
						(list '(La1i (pSuccNat pTheNat)) '(La1i bkL_gszH) '(word_belowNat anll)
							'(Lsyl anr anll) '(La1i (bkS_TaddNat bkS_sumNat))
							'(mpbird (Lsyl ordLtCongR (Lsyl bkL_gszAt (word_belowNat anll)))
								(sylc bkL_in1 anlr anr)))))))
		(define (bkL-s2 wM wT wq) (list 'bkS_Tsyl3 'bkL_in2 wM wT wq))
		(theorem F bkL_inj1 ((L J M class) (T q T2 q2 set))
			#"word_below (bk_gl L J M) T -> word_below (bk_size L J M T) q -> word_below (bk_gl L J M) T2 -> word_below (bk_size L J M T2) q2 -> pAdd (bk_ns L J M T) q = pAdd (bk_ns L J M T2) q2 -> T = T2 /\ q = q2"
			(mm1-proof
				(let*
					((nat (lambda (k) (list 'word_belowNat (bkA 5 k))))
						(lt (lambda (k) (list 'Lsyl 'anr (bkA 5 k)))))
					(with-dummies (aux1 aux2)
						(bkE 5
							(bkS_nApp 'bkS_sumUniq
								(list '(La1i pTheNat) '(La1i bkL_szH) (nat 1) (lt 1) (nat 3) (lt 3) (nat 2) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_szAt (nat 1))) (lt 2)) (nat 4) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_szAt (nat 3))) (lt 4)) (bkA 5 5))))))))
		(theorem F bkL_inj2 ((L J class) (M T q M2 T2 q2 set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> word_below (bk_size L J M T) q -> word_below (ms (bk_n L J)) M2 -> word_below (bk_gl L J M2) T2 -> word_below (bk_size L J M2 T2) q2 -> pAdd (bk_gs L J M) (pAdd (bk_ns L J M T) q) = pAdd (bk_gs L J M2) (pAdd (bk_ns L J M2 T2) q2) -> M = M2 /\ pAdd (bk_ns L J M T) q = pAdd (bk_ns L J M2 T2) q2"
			(mm1-proof
				(let*
					((nat (lambda (k) (list 'word_belowNat (bkA 7 k))))
						(lt (lambda (k) (list 'Lsyl 'anr (bkA 7 k)))) (NA '(La1i (bkS_TaddNat bkS_sumNat))))
					(with-dummies (aux1 aux2)
						(bkE 7
							(bkS_nApp 'bkS_sumUniq
								(list '(La1i (pSuccNat pTheNat)) '(La1i bkL_gszH) (nat 1) (lt 1) (nat 4) (lt 4) NA (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_gszAt (nat 1))) (list 'sylc 'bkL_in1 (bkA 7 2) (bkA 7 3))) NA (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_gszAt (nat 4))) (list 'sylc 'bkL_in1 (bkA 7 5) (bkA 7 6))) (bkA 7 7))))))))
		(theorem F bkL_inj3 ((L class) (j M T q j2 M2 T2 q2 set))
			#"(word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (word_below (bk_nb L) j2 /\ word_below (ms (bk_n L j2)) M2) /\ (word_below (bk_gl L j2 M2) T2 /\ word_below (bk_size L j2 M2 T2) q2) -> bk_idx L j M T q = bk_idx L j2 M2 T2 q2 -> j = j2 /\ pAdd (bk_gs L j M) (pAdd (bk_ns L j M T) q) = pAdd (bk_gs L j M2) (pAdd (bk_ns L j M2 T2) q2)"
			(mm1-proof
				(let*
					((wj '(Lsyl anll anll)) (wM '(Lsyl anlr anll)) (wT '(Lsyl anrl anll))
						(wq '(Lsyl anrr anll)) (wj2 '(Lsyl anll anlr)) (wM2 '(Lsyl anlr anlr))
						(wT2 '(Lsyl anrl anlr)) (wq2 '(Lsyl anrr anlr)) (NA '(La1i (bkS_TaddNat bkS_sumNat)))
						(nat (lambda (w) (list 'word_belowNat w))) (lt (lambda (w) (list 'Lsyl 'anr w))))
					(let*
						((L3
								(bkS_nApp 'bkS_sumUniq (list '(La1i pTheNat) '(La1i bkL_bszH) (nat wj) (lt wj) (nat wj2) (lt wj2) NA (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_bszAt (nat wj))) (bkL-s2 wM wT wq)) NA (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkL_bszAt (nat wj2))) (bkL-s2 wM2 wT2 wq2)) 'anr))))
						(let* ((JJ (list 'opsSym (list 'Lsyl 'anl L3))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
								(bkE 3 (list 'iand (list 'Lsyl 'anl L3) (list 'mEqTrd (list 'Lsyl 'anr L3) (list 'Taddeqd (list 'Lsyl 'bkLc_k_bk_gs_1 JJ) (list 'Lsyl 'Taddeq1 (list 'Lsyl 'bkLc_k_bk_ns_1 JJ))))))))))))
		(theorem F bkL_idxInj ((L class) (j M T q j2 M2 T2 q2 set))
			#"(word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (word_below (bk_nb L) j2 /\ word_below (ms (bk_n L j2)) M2) /\ (word_below (bk_gl L j2 M2) T2 /\ word_below (bk_size L j2 M2 T2) q2) -> bk_idx L j M T q = bk_idx L j2 M2 T2 q2 -> (j = j2 /\ M = M2) /\ (T = T2 /\ q = q2)"
			(mm1-proof
				(let*
					((wj '(Lsyl anll anll)) (wM '(Lsyl anlr anll)) (wT '(Lsyl anrl anll))
						(wq '(Lsyl anrr anll)) (wj2 '(Lsyl anll anlr)) (wM2 '(Lsyl anlr anlr))
						(wT2 '(Lsyl anrl anlr)) (wq2 '(Lsyl anrr anlr)) (NA '(La1i (bkS_TaddNat bkS_sumNat)))
						(nat (lambda (w) (list 'word_belowNat w))) (lt (lambda (w) (list 'Lsyl 'anr w))))
					(let* ((I3 '(bkS_Tsyl3 bkL_inj3 anll anlr anr)))
						(let* ((JJ (list 'opsSym (list 'Lsyl 'anl I3))))
							(let*
								((wM2 (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'Tsuceq (list 'Lsyl 'bkLc_k_bk_n_1 JJ))) wM2)) (wT2 (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'bkLc_k_bk_gl_1 JJ)) wT2)) (wq2 (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'bkLc_k_bk_size_1 JJ)) wq2)))
								(let* ((I2 (bkS_nApp 'bkL_inj2 (list wM wT wq wM2 wT2 wq2 (list 'Lsyl 'anr I3))))) (let* ((MM (list 'opsSym (list 'Lsyl 'anl I2)))) (let* ((I1 (bkS_nApp 'bkL_inj1 (list wT wq (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'bkLc_k_bk_gl_2 MM)) wT2) (list 'mpbid (list 'Lsyl 'xBelowBound (list 'Lsyl 'bkLc_k_bk_size_2 MM)) wq2) (list 'mEqTrd (list 'Lsyl 'anr I2) (list 'Lsyl 'Taddeq1 (list 'Lsyl 'bkLc_k_bk_ns_2 MM))))))) (refine (bkE 3 (list 'iand (list 'iand (list 'Lsyl 'anl I3) (list 'Lsyl 'anl I2)) I1))))))))))))
		# Slot encodings are sets: graphs of pairs with finite indexes and one value per index
		(def F local bkL_fn ((S class) (dummy b c i set)) wff
			#"A. i A. b A. c (bytes_at S i b -> bytes_at S i c -> b =s c)")
		(def F local bkL_ok ((S class) (dummy b i t set)) wff
			#"(A. t (t ec. S -> E. i E. b zOp i b t) /\ bkMe_fin S) /\ bkL_fn S")
		(theorem F bkL_fnUse ((S class) (i b c set)) #"bkL_fn S -> bytes_at S i b -> bytes_at S i c -> b =s c"
			'(Lsyl (!! get aux3 @ bi1d @ imeq2d @ imeqd edgeR eqeq2) @ Lsyl
				(!! get aux1 @ bi1d @ aleqd @ imeqd edgeR @ imeq2d eqeq1) @ !! get aux2 @ bi1d @ aleqd @ aleqd @ imeqd
				edgeL @ imeqd edgeL biidd))
		(theorem F bkL_okSh ((S class) (bound t i b set)) #"bkL_ok S -> t ec. S -> E. i E. b zOp i b t"
			'(Lsyl (!! eal t) anll))
		(theorem F bkL_repOne ((bound z b y c p set) (S class))
			#"bkL_ok S -> bytes_at S y c -> zOp y c p -> A. z (E. b (bytes_at S y b /\ zOp y b z) -> z =s p)"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ exp @ !! iald z @ Lcom12 @ !! eex b @ Lcom12 @ exp @ sylc opUnique
					(mpbid (Lsyl fOpR @ Lmpd anllr @ sylc bkL_fnUse (Lsyl anr an3l) anrl) anrr) anlr)))
		(theorem F bkL_rename ((bound b c set) (S class) (y set))
			#"E. b bytes_at S y b -> E. c bytes_at S y c"
			'(!! eex b @ !! put c @ bi2d edgeR))
		(theorem F bkL_repFun ((S class) (bound x y z b set))
			#"bkL_ok S -> A. y E. x A. z (E. b (bytes_at S y b /\ zOp y b z) -> z =s x)"
			'(!! iald y @ casesd
				(Lcom12 @ !! eex c @ Lcom12 @ exp @ Lmpd (La1i (!! orderedPairExists x)) @ !! eximd x @ exp @
					Lmpd anr (sylc bkL_repOne anll anlr))
				(exp @ Lsyl iex @ !! iald z @ exp @ sylc absurd anlr
					(Lsyl bkL_rename @ Lsyl (!! eximi b anl) anr))))
		(theorem F bkL_shapeAt ((bound b y z set) (S class))
			#"z ec. S -> E. b zOp y b z -> E. b (bytes_at S y b /\ zOp y b z)"
			'(!! eximd b @ exp @ iand (Lsyl bsEdge @ iand anr anl) anr))
		(theorem F bkL_idxFin ((bound b y set) (S class)) #"bkL_ok S -> E. b bytes_at S y b -> finiteNat y"
			(with-dummies (aux1 aux2 aux3) '(Lcom12 @ !! eex b @ Lcom12 @ Lsyl bkMe_finUse anlr)))
		(theorem F bkL_repBack ((bound z y b set) (S class) (O set))
			#"zOmega O -> bkL_ok S -> z ec. S -> E. y (y es. O /\ E. b (bytes_at S y b /\ zOp y b z))"
			'(exp @ exp @ Lmpd (sylc (!! bkL_okSh z y b) anlr anr) @ !! eximd y @ exp @ iand
				(mpbird (Lsyl omegaFinite an3l) @ sylc bkL_idxFin anllr
					(Lsyl (!! eximi b anl) @ sylc bkL_shapeAt anlr anr)) (sylc bkL_shapeAt anlr anr)))
		(theorem F bkL_repFwd ((bound y b set) (S class) (O z set))
			#"E. y (y es. O /\ E. b (bytes_at S y b /\ zOp y b z)) -> z ec. S"
			'(!! eex y @ Lsyl (!! eex b @ sylc bsAtMember anr anl) anr))
		(theorem F bkL_eqOf ((bound w set) (s set) (S class)) #"A. w (w es. s <-> w ec. S) -> s = S"
			'(!! alimi w @ bitr mMember))
		(theorem F bkL_repClose ((bound s w set) (S class) (P (wff w)))
			#"A. w (P <-> w ec. S) -> E. s A. w (w es. s <-> P) -> E. s s = S"
			'(!! eximd s @ exp @ Lsyl bkL_eqOf @ sylc (al2imi bitr) anr anl))
		(theorem F bkL_mat ((S class) (bound s set)) #"bkL_ok S -> E. s s = S"
			'(!! eex O
				(exp @ sylc bkL_repClose
					(!! iald w @ ibid (La1i bkL_repFwd) (sylc (!! bkL_repBack w y b) anl anr))
					(Lsyl (! ax_rep s y w O _) (Lsyl (!! bkL_repFun s y w b) anr))) (!! omegaExists O)))
		(theorem F bkL_okOne ((L class)) #"bkL_ok (bytes_one L)"
			'(iani (iani (!! ax_gen t (!! bytes_cleanRel aux1 aux2)) bkMe_finOne) @ !! ax_gen i @ !! ax_gen b @ !! ax_gen
				c @ exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anr @ Lsyl (bi1i bytes_oneAt) anl)
				(opsSym @ Lsyl anr @ Lsyl (bi1i bytes_oneAt) anr)))
		(theorem F bkL_okPad ((N class)) #"bkL_ok (bk_pad N)"
			'(iani (iani (!! ax_gen t (!! bytes_cleanRel aux1 aux2)) bkMe_finPad) @ !! ax_gen i @ !! ax_gen b @ !! ax_gen
				c @ exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anr @ Lsyl (bi1i bkMe_padAt) anl)
				(opsSym @ Lsyl anr @ Lsyl (bi1i bkMe_padAt) anr)))
		(theorem F bkL_belU ((M N class) (i b set)) #"bkMe_bel M N -> bytes_at M i b -> word_below N i"
			'(Lsyl (!! get aux1 @ bi1d @ imeqd edgeR biidd) @ !! get aux2 @ bi1d @ aleqd @ imeqd edgeL xBelowIdx))
		(theorem F bkL_finU ((M class) (i b set)) #"bkMe_fin M -> bytes_at M i b -> finiteNat i"
			'(Lsyl (!! get aux1 @ bi1d @ imeqd edgeR biidd) @ !! get aux2 @ bi1d @ aleqd @ imeqd edgeL bFin))
		(theorem F bkL_fnCatP ((A N B class) (i b c set))
			#"pNat N -> bkMe_bel A N -> bkMe_fin B -> bkL_fn A -> bkL_fn B -> bytes_at (bytes_cat A N B) i b -> bytes_at (bytes_cat A N B) i c -> b =s c"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 7 n))))
					(let*
						((W `(sylc bkL_belU (anwll ,(h 2)) (Lsyl anr anl)))
							(W2 `(sylc bkL_belU (anwll ,(h 2)) anr))
							(nj `(Lsyl indNatCv (sylc bkL_finU (anwll ,(h 3)) (Lsyl anl (Lsyl anr anl)))))
							(nk `(Lsyl indNatCv (sylc bkL_finU (anwll ,(h 3)) (Lsyl anl anr)))))
						(refine
							(bkE 7
								`(Lmpd (Lsyl (bi1i (!! bytes_catAt j)) ,(h 6)) (eord (exp (Lmpd (Lsyl (bi1i (!! bytes_catAt k)) (anwl ,(h 7))) (eord (exp (bkS_Tsyl3 bkL_fnUse (anwll ,(h 4)) anlr anr)) (!! opsElim k (exp (word_noUp (Lsyl indNatCv (Lsyl anl ,W)) ,nk (Lsyl anr ,W) (Lsyl anr anr))))))) (!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! bytes_catAt k)) (anwl ,(h 7))) (eord (exp (word_noUp (Lsyl indNatCv (Lsyl anl ,W2)) ,nj (Lsyl anr ,W2) (Lsyl anr (Lsyl anr anl)))) (!! opsElim k (exp (bkS_Tsyl3 bkL_fnUse (anwll ,(h 5)) (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) (wrLe_cancelD ,nj ,nk (anwll ,(h 1)) (mEqTrd (Lsyl anr (Lsyl anr anl)) (opsSym (Lsyl anr anr)))))) (Lsyl anl (Lsyl anr anl))) (Lsyl anl anr))))))))))))))))
		(theorem F bkL_okCat ((A N B class))
			#"pNat N -> bkMe_bel A N -> bkL_ok A -> bkL_ok B -> bkL_ok (bytes_cat A N B)"
			(mm1-proof
				(let*
					((P
							(bkS_nApp 'bkL_fnCatP
								(list (list 'anwll (bkA 4 1)) (list 'anwll (bkA 4 2)) (list 'anwll (list 'Lsyl 'anlr (bkA 4 4))) (list 'anwll (list 'Lsyl 'anr (bkA 4 3))) (list 'anwll (list 'Lsyl 'anr (bkA 4 4))) 'anlr 'anr))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
						(bkE 4
							(list 'iand
								(list 'iand '(La1i (!! ax_gen t bytes_cleanRel)) (list 'bkS_Tsyl3 'bkMe_finCat (bkA 4 1) (list 'Lsyl 'anlr (bkA 4 3)) (list 'Lsyl 'anlr (bkA 4 4))))
								(list '!! 'iald 'i (list '!! 'iald 'b (list '!! 'iald 'c (list 'exp (list 'exp P)))))))))))
		(define (bkL-okT t)
			(let ((%m0 t))
				(cond ((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'one) (mm1-null? (cdr %m0))) 'bkL_okOne)
					((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'pad) (mm1-pair? (cdr %m0))
							(mm1-null? (cdr (cdr %m0)))) (let* ((n (car (cdr %m0)))) 'bkL_okPad))
					((and (mm1-pair? %m0) (mm1-equal? (car %m0) 'cat) (mm1-pair? (cdr %m0))
							(mm1-pair? (cdr (cdr %m0))) (mm1-pair? (cdr (cdr (cdr %m0))))
							(mm1-null? (cdr (cdr (cdr (cdr %m0))))))
						(let* ((l (car (cdr %m0))) (n (car (cdr (cdr %m0)))) (r (car (cdr (cdr (cdr %m0))))))
							(bkMp 'bkL_okCat (bkM-nat n) (bkMe-bel l) (bkL-okT l) (bkL-okT r))))
					(else (error "match: no arm matches" %m0)))))
		(theorem F bkL_okE2 ((B C class)) #"bkL_ok (bk_e2 B C)"
			(bkL-okT bkMe-e2))
		(theorem F bkL_okE3 ((B C D class)) #"bkL_ok (bk_e3 B C D)"
			(bkL-okT bkMe-e3))
		(theorem F bkL_okE4 ((B C D E class)) #"bkL_ok (bk_e4 B C D E)"
			(bkL-okT bkMe-e4))
		(theorem F bkL_okAbs ((O G A class)) #"bkL_ok (bk_eAbs O G A)"
			(bkL-okT bkMe-abs))
		(theorem F bkL_okMovI ((G X class)) #"bkL_ok (bk_eMovI G X)"
			(bkL-okT bkMe-movI))
		(theorem F bkL_okCong ((A B class)) #"A = B -> (bkL_ok A <-> bkL_ok B)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'bkL_ok 0))))
		# `(bkL-ow e)` proves `e -> bkL_ok E` for a formula whose disjuncts each fix `E` to a slot encoding, else `#f`
		(define (bkL-encOk x)
			(let ((%m1 x))
				(cond ((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eLd)) 'bkL_okAbs)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eSt)) 'bkL_okAbs)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eMovI)) 'bkL_okMovI)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eMovR)) 'bkL_okE3)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eAdd)) 'bkL_okE3)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eSub)) 'bkL_okE3)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eJrcxz)) 'bkL_okE2)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eJmp) (mm1-null? (cdr %m1))) 'bkL_okE2)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eSys) (mm1-null? (cdr %m1))) 'bkL_okE2)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eLdx) (mm1-null? (cdr %m1))) 'bkL_okE4)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eStx) (mm1-null? (cdr %m1))) 'bkL_okE4)
					((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'bk_eShr)) 'bkL_okE4) (#true #false)
					(else (error "match: no arm matches" %m1)))))
		(define (bkL-ow e)
			(mm1-lazy
				(let ((%m6 e))
					(cond
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'or) (mm1-pair? (cdr %m6))
								(mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6)))))
							(let* ((a (car (cdr %m6))) (b (car (cdr (cdr %m6)))))
								(tac-bind (bkL-ow a) (lambda (pa) (tac-bind (bkL-ow b) (lambda (pb) (tac-return (if (mm1-truthy pa) (if (mm1-truthy pb) (list 'eori pa pb) #false) #false))))))))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'wex) (mm1-pair? (cdr %m6))
								(mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6)))))
							(let* ((a (car (cdr (cdr %m6)))))
								(tac-bind (bkL-ow a) (lambda (pa) (tac-return (if (mm1-truthy pa) (list 'eex pa) #false))))))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'wa) (mm1-pair? (cdr %m6))
								(mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6)))))
							(let* ((a (car (cdr %m6))) (b (car (cdr (cdr %m6)))))
								(tac-bind (bkL-ow b) (lambda (pb) (if (mm1-truthy pb) (tac-return (list 'Lsyl pb 'anr)) (tac-bind (bkL-ow a) (lambda (pa) (tac-return (if (mm1-truthy pa) (list 'Lsyl pa 'anl) #false)))))))))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'wceq) (mm1-pair? (cdr %m6))
								(mm1-equal? (car (cdr %m6)) 'E) (mm1-pair? (cdr (cdr %m6)))
								(mm1-null? (cdr (cdr (cdr %m6)))))
							(let* ((x (car (cdr (cdr %m6)))))
								(tac-return (begin (define l (bkL-encOk x)) (if (mm1-truthy l) (list 'mpbird '(Lsyl bkL_okCong Lid) (list 'La1i l)) #false)))))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'bk_ltCode))
							(let* ((args (cdr %m6)))
								(tac-bind (sem-unfold 'bk_ltCode args) (lambda (%v8) (bkL-ow %v8)))))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'bk_mcode))
							(let* ((args (cdr %m6)))
								(tac-bind (sem-unfold 'bk_mcode args) (lambda (%v9) (bkL-ow %v9)))))
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'bk_jcode))
							(let* ((args (cdr %m6)))
								(tac-bind (sem-unfold 'bk_jcode args) (lambda (%v10) (bkL-ow %v10)))))
						(#true (tac-return #false)) (else (mm1-error "match: no arm matches" %m6))))))
		(theorem F bkL_insOk ((L D J M T Q E class)) #"bk_ins L D J M T Q E -> bkL_ok E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (tac-bind (sem-unfold 'bk_ins '(L D J M T Q E)) (lambda (%v11) (bkL-ow %v11))))))
		(theorem F bkL_insSet ((L D J M T Q E class) (bound e set)) #"bk_ins L D J M T Q E -> E. e e = E"
			'(Lsyl bkL_mat bkL_insOk))
		(theorem F bkL_lenNat ((A class)) #"pNat (bk_len A)"
			(with-dummies (aux1 aux2) 'pTheNat))
		(theorem F bkL_cd ((G a b c wff) (h #"G -> a -> b -> c")) #"G -> a /\ b -> c"
			'(exp @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anl anr) @ Lsyl h anl))
		# Jump-argument phases `2 t + 1`, `2 t + 2`, `4 k + 1` in binary: odd and even numerals are distinct
		(theorem F bkL_u2e () #"ms (ms mz) = u2"
			`(Teqtr (Tsuceq wrW_s0) ,(bkM-suc 1)))
		(theorem F bkL_m2Nat ((S class)) #"pNat (pMul u2 S)"
			'(ax_mp tu2 bkMe_mulNat))
		(theorem F bkL_qO ((S class)) #"pNat S -> pAdd (pMul u2 S) u1 = Tb1 S"
			'(mEqTrd (Taddeqd (La1i (ax_mp (Teqcom bkL_u2e) Tmuleq1)) (La1i (Teqcom wrW_s0))) (Db1mul21 Lid)))
		(theorem F bkL_qE ((S class)) #"pNat S -> pAdd (pMul u2 S) u2 = Tb0 (ms S)"
			`(mEqTrd (La1i (ax_mp (Teqcom ,(bkM-suc 1)) Taddeq2)) @ mEqTrd
				(La1i (ax_mp tu1 (ax_mp bkL_m2Nat pAddS))) @ mEqTrd (Lsyl Tsuceq bkL_qO) (Dsucb1 Lid)))
		(theorem F bkL_q5 ((N class)) #"pNat N -> pAdd (pMul u4 N) u1 = Tb1 (Tb0 N)"
			(let* ((Y '(mEqTrd (La1i (ax_mp (Teqcom bkL_u2e) Tmuleq1)) (Dmul21 Lid))))
				`(mEqTrd
					(Lsyl Taddeq1
						(mEqTrd (Dmulcom (La1i tu4) Lid)
							(mEqTrd (Dmuladd Lid (La1i tu2) (La1i tu2)) (Lsyl Tb0eq (Dmulcom Lid (La1i tu2))))))
					(mEqTrd (Taddeq2d (La1i (Teqcom wrW_s0)))
						(mEqTrd (Dadd12 (La1i (ax_mp bkL_m2Nat Tb0Nat)))
							(mEqTrd (Dsucb0 (La1i bkL_m2Nat)) (Lsyl Tb1eq ,Y)))))))
		(theorem F bkL_b1Nat ((A class)) #"pNat A -> pNat (Tb1 A)"
			'(Lsyl pSuccNat Tb0Nat))
		(theorem F bkL_ltNe ((X Y class)) #"pNat Y -> paLT X Y -> ~ X = Y"
			'(exp @ mtd (Lsyl ordIrrefl anl) (exp @ mpbid (Lsyl word_ltCongL anr) (Lsyl anr anl))))
		(theorem F bkL_b0lt ((A B class)) #"pNat A -> paLT A B -> paLT (Tb0 A) (Tb0 B)"
			'(exp @ bkS_Tsyl3 ordTrans (sylc pAddNat anl anl) (bkS_Tsyl3 wrW_ltAddL anl anl anr)
				(mpbird (Lsyl word_ltCongL (Daddcom anl (sylc bkS_nltNat anl anr)))
					(bkS_Tsyl3 wrW_ltAddL anl (sylc bkS_nltNat anl anr) anr))))
		(theorem F bkL_sInj ((A B class)) #"pNat A -> pNat B -> ms A = ms B -> A = B"
			'(exp @ exp @ Lmpd (sylc bkS_Ttri anlr anll) @ eord
				(eord (exp anr)
					(exp @ sylc absurd (Lsyl ordIrrefl (Lsyl pSuccNat (Lsyl anlr anl)))
						(mpbid (Lsyl word_ltCongL (Lsyl anr anl)) (sylc bkL_ltS (Lsyl anll anl) anr))))
				(exp @ sylc absurd (Lsyl ordIrrefl (Lsyl pSuccNat (Lsyl anll anl)))
					(mpbid (Lsyl word_ltCongL (opsSym (Lsyl anr anl))) (sylc bkL_ltS (Lsyl anlr anl) anr)))))
		(theorem F bkL_b0inj ((A B class)) #"pNat A -> pNat B -> Tb0 A = Tb0 B -> A = B"
			'(exp @ exp @ Lmpd (sylc bkS_Ttri anlr anll) @ eord
				(eord (exp anr)
					(exp @ sylc absurd (Lsyl ordIrrefl (Lsyl Tb0Nat (Lsyl anlr anl)))
						(mpbid (Lsyl word_ltCongL (Lsyl anr anl)) (sylc bkL_b0lt (Lsyl anll anl) anr))))
				(exp @ sylc absurd (Lsyl ordIrrefl (Lsyl Tb0Nat (Lsyl anll anl)))
					(mpbid (Lsyl word_ltCongL (opsSym (Lsyl anr anl))) (sylc bkL_b0lt (Lsyl anlr anl) anr)))))
		(theorem F bkL_b1inj ((A B class)) #"pNat A -> pNat B -> Tb1 A = Tb1 B -> A = B"
			(bkE 3
				'(bkS_Tsyl3 bkL_b0inj anll anlr
					(bkS_Tsyl3 bkL_sInj (Lsyl Tb0Nat anll) (Lsyl Tb0Nat anlr)
						(mEqTrd (Dsucb0 anll) (mEqTrd anr (opsSym (Dsucb0 anlr))))))))
		(theorem F bkL_lt01 ((A class)) #"pNat A -> paLT (Tb0 A) (Tb1 A)"
			'(mpbid (Lsyl ordLtCongR (Dsucb0 Lid)) (Lsyl ordLtSuccSelf (Lsyl Tb0Nat Lid))))
		(theorem F bkL_lt10 ((A class)) #"pNat A -> paLT (Tb1 A) (Tb0 (ms A))"
			'(mpbid (Lsyl ordLtCongR (Dsucb1 Lid)) (Lsyl ordLtSuccSelf (Lsyl bkL_b1Nat Lid))))
		(theorem F bkL_par ((A B class)) #"pNat A -> pNat B -> ~ Tb1 A = Tb0 B"
			(mm1-proof
				(let* ((nA '(Lsyl anl anl)) (nB '(Lsyl anr anl)))
					(let* ((flip (lambda (p) (list 'Lsyl '(ax_mp Teqcom con3) p))))
						(refine
							`(exp
								(Lmpd (sylc bkS_Ttri anl anr) (eord (eord (exp ,(flip `(sylc bkL_ltNe (Lsyl bkL_b1Nat ,nA) (mpbird (Lsyl word_ltCongL (Lsyl Tb0eq anr)) (Lsyl bkL_lt01 ,nA))))) (exp ,(flip `(sylc bkL_ltNe (Lsyl bkL_b1Nat ,nA) (bkS_Tsyl3 ordTrans (Lsyl Tb0Nat ,nB) (sylc bkL_b0lt ,nB anr) (Lsyl bkL_lt01 ,nA)))))) (exp (sylc bkL_ltNe (Lsyl Tb0Nat ,nB) (Lmpd (sylc ordSuccBound ,nA anr) (eord (exp (mpbid (Lsyl ordLtCongR (Lsyl Tb0eq anr)) (Lsyl bkL_lt10 (Lsyl anl (Lsyl anl anl))))) (exp (bkS_Tsyl3 ordTrans (Lsyl bkL_b1Nat (Lsyl anl (Lsyl anl anl))) (Lsyl bkL_lt10 (Lsyl anl (Lsyl anl anl))) (sylc bkL_b0lt (Lsyl pSuccNat (Lsyl anl (Lsyl anl anl))) anr)))))))))))))))
		(theorem F bkL_jOO ((S S2 class))
			#"pNat S -> pNat S2 -> pAdd (pMul u2 S) u1 = pAdd (pMul u2 S2) u1 -> S = S2"
			(bkE 3
				'(bkS_Tsyl3 bkL_b1inj anll anlr
					(mEqTrd (opsSym (Lsyl bkL_qO anll)) (mEqTrd anr (Lsyl bkL_qO anlr))))))
		(theorem F bkL_jEE ((S S2 class))
			#"pNat S -> pNat S2 -> pAdd (pMul u2 S) u2 = pAdd (pMul u2 S2) u2 -> S = S2"
			(bkE 3
				'(bkS_Tsyl3 bkL_sInj anll anlr
					(bkS_Tsyl3 bkL_b0inj (Lsyl pSuccNat anll) (Lsyl pSuccNat anlr)
						(mEqTrd (opsSym (Lsyl bkL_qE anll)) (mEqTrd anr (Lsyl bkL_qE anlr)))))))
		(theorem F bkL_jOE ((S S2 class) (P wff))
			#"pNat S -> pNat S2 -> pAdd (pMul u2 S) u1 = pAdd (pMul u2 S2) u2 -> P"
			(bkE 3
				'(sylc absurd (sylc bkL_par anll (Lsyl pSuccNat anlr))
					(mEqTrd (opsSym (Lsyl bkL_qO anll)) (mEqTrd anr (Lsyl bkL_qE anlr))))))
		(theorem F bkL_jO5 ((S N class))
			#"pNat S -> pNat N -> pAdd (pMul u2 S) u1 = pAdd (pMul u4 N) u1 -> S = Tb0 N"
			(bkE 3
				'(bkS_Tsyl3 bkL_b1inj anll (Lsyl Tb0Nat anlr)
					(mEqTrd (opsSym (Lsyl bkL_qO anll)) (mEqTrd anr (Lsyl bkL_q5 anlr))))))
		(theorem F bkL_jE5 ((S N class) (P wff))
			#"pNat S -> pNat N -> pAdd (pMul u2 S) u2 = pAdd (pMul u4 N) u1 -> P"
			(bkE 3
				'(sylc absurd (sylc bkL_par (Lsyl Tb0Nat anlr) (Lsyl pSuccNat anll))
					(opsSym (mEqTrd (opsSym (Lsyl bkL_qE anll)) (mEqTrd anr (Lsyl bkL_q5 anlr)))))))
		(theorem F bkL_nz ((X C class)) #"pNat X -> paLT mz C -> ~ pAdd X C = mz"
			'(exp @ mtd (Lsyl ordZeroLeast anl)
				(exp @ mpbid (Lsyl ordLtCongR anr)
					(mpbid (Lsyl word_ltCongL (Dadd02 (Lsyl anl anl)))
						(bkS_Tsyl3 wrW_ltAddL (La1i pZeroNat) (Lsyl anl anl) (Lsyl anr anl))))))
		(theorem F bkL_nzO ((S class)) #"~ pAdd (pMul u2 S) u1 = mz"
			'(ax_mp bkS_nzLt1 (ax_mp bkL_m2Nat bkL_nz)))
		(theorem F bkL_nzE ((S class)) #"~ pAdd (pMul u2 S) u2 = mz"
			`(ax_mp ,(bkM-lt 0 2) (ax_mp bkL_m2Nat bkL_nz)))
		(theorem F bkL_nz5 ((N class)) #"~ pAdd (pMul u4 N) u1 = mz"
			'(ax_mp bkS_nzLt1 (ax_mp (ax_mp tu4 bkMe_mulNat) bkL_nz)))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'pMul 'Tmuleq1 'Tmuleq2))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'pAdd 'Taddeq1 'Taddeq2))
		(define (bkL-mem x l) (if (mm1-null? l) #false (if (mm1-equal? x (car l)) #true (bkL-mem x (cdr l)))))
		(define bkL-irs
			'(ir_op ir_eff ir_br ir_jmp ir_exit ir_l1 ir_l2 ir_l3 ir_s ir_n1 ir_n2 ir_n3 ir_n4 ir_n5 ir_n6
				ir_n7 ir_n8 ir_n9 ir_n10 ir_n11 ir_n12 ir_n13 ir_fConst1 ir_fConst64 ir_fEq64 ir_fLtU64
				ir_fAdd64 ir_fSub64 ir_fGet ir_fAddr ir_fTable ir_eSet ir_tWord ir_kOp ir_kJmp))
		(define (bkL-nm e)
			(mm1-lazy
				(let ((%m14 e))
					(cond
						((mm1-pair? %m14)
							(let* ((h (car %m14)) (args (cdr %m14)))
								(if (mm1-truthy (bkL-mem h bkL-irs)) (tac-bind (sem-unfold h args) (lambda (%v16) (bkL-nm %v16))) (tac-return e))))
						(#true (tac-return e)) (else (mm1-error "match: no arm matches" %m14))))))
		(define (bkL-set e)
			(mm1-lazy
				(tac-bind (bkL-nm e)
					(lambda (%m19)
						(cond
							((and (mm1-pair? %m19) (mm1-equal? (car %m19) 'cv) (mm1-pair? (cdr %m19)) (mm1-null? (cdr (cdr %m19))))
								(tac-return 'ir_setIsSet))
							((and (mm1-pair? %m19) (mm1-equal? (car %m19) 'cz) (mm1-null? (cdr %m19)))
								(tac-return 'ir_czIsSet))
							((and (mm1-pair? %m19) (mm1-equal? (car %m19) 'ir_pair) (mm1-pair? (cdr %m19)) (mm1-pair? (cdr (cdr %m19))) (mm1-null? (cdr (cdr (cdr %m19)))))
								(let* ((a (car (cdr %m19))) (b (car (cdr (cdr %m19))))) (tac-bind (bkL-set a) (lambda (%v21) (tac-bind (bkL-set b) (lambda (%v22) (tac-return (bkMp 'ir_pairIsSet %v21 %v22))))))))
							(else (mm1-error "match: no arm matches" %m19)))))))
		# match trees `A`, `C` with `p: G -> A = C`: `('clash pf)` or `('ok eqs)`, `eqs` of `(x y p)` with `p: G -> x = y`
		(define (bkL-tu A C p)
			(mm1-lazy
				(tac-bind
					(tac-bind (bkL-nm A)
						(lambda (%v46) (tac-bind (bkL-nm C) (lambda (%v47) (tac-return (list %v46 %v47))))))
					(lambda (%m44)
						(cond
							((and (mm1-pair? %m44) (mm1-pair? (car %m44)) (mm1-equal? (car (car %m44)) 'ir_pair) (mm1-pair? (cdr (car %m44))) (mm1-pair? (cdr (cdr (car %m44)))) (mm1-null? (cdr (cdr (cdr (car %m44))))) (mm1-pair? (cdr %m44)) (mm1-pair? (car (cdr %m44))) (mm1-equal? (car (car (cdr %m44))) 'ir_pair) (mm1-pair? (cdr (car (cdr %m44)))) (mm1-pair? (cdr (cdr (car (cdr %m44))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m44)))))) (mm1-null? (cdr (cdr %m44))))
								(let* ((a1 (car (cdr (car %m44)))) (a2 (car (cdr (cdr (car %m44))))) (c1 (car (cdr (car (cdr %m44))))) (c2 (car (cdr (cdr (car (cdr %m44))))))) (tac-bind (tac-bind (tac-bind (tac-bind (bkL-set a1) (lambda (%v48) (tac-return (list 'La1i %v48)))) (lambda (%v52) (tac-bind (tac-bind (bkL-set a2) (lambda (%v49) (tac-return (list 'La1i %v49)))) (lambda (%v53) (tac-bind (tac-bind (bkL-set c1) (lambda (%v50) (tac-return (list 'La1i %v50)))) (lambda (%v54) (tac-bind (tac-bind (bkL-set c2) (lambda (%v51) (tac-return (list 'La1i %v51)))) (lambda (%v55) (tac-return (list %v52 %v53 %v54 %v55 p)))))))))) (lambda (%v56) (tac-return (bkS_nApp 'ir_pairInjC %v56)))) (lambda (q) (tac-bind (bkL-tu a1 c1 (list 'Lsyl 'anl q)) (lambda (r1) (let ((%m56 r1)) (cond ((and (mm1-pair? %m56) (mm1-equal? (car %m56) 'clash) (mm1-pair? (cdr %m56)) (mm1-null? (cdr (cdr %m56)))) (tac-return r1)) ((and (mm1-pair? %m56) (mm1-equal? (car %m56) 'ok) (mm1-pair? (cdr %m56)) (mm1-null? (cdr (cdr %m56)))) (let* ((e1 (car (cdr %m56)))) (tac-bind (bkL-tu a2 c2 (list 'Lsyl 'anr q)) (lambda (r2) (tac-return (let ((%m57 r2)) (cond ((and (mm1-pair? %m57) (mm1-equal? (car %m57) 'clash) (mm1-pair? (cdr %m57)) (mm1-null? (cdr (cdr %m57)))) r2) ((and (mm1-pair? %m57) (mm1-equal? (car %m57) 'ok) (mm1-pair? (cdr %m57)) (mm1-null? (cdr (cdr %m57)))) (let* ((e2 (car (cdr %m57)))) (list 'ok (sem-app e1 e2)))) (else (error "match: no arm matches" %m57))))))))) (else (mm1-error "match: no arm matches" %m56))))))))))
							((and (mm1-pair? %m44) (mm1-pair? (car %m44)) (mm1-equal? (car (car %m44)) 'ir_pair) (mm1-pair? (cdr (car %m44))) (mm1-pair? (cdr (cdr (car %m44)))) (mm1-null? (cdr (cdr (cdr (car %m44))))) (mm1-pair? (cdr %m44)) (mm1-pair? (car (cdr %m44))) (mm1-equal? (car (car (cdr %m44))) 'cz) (mm1-null? (cdr (car (cdr %m44)))) (mm1-null? (cdr (cdr %m44))))
								(let* ((a1 (car (cdr (car %m44))))) (tac-bind (tac-bind (tac-bind (tac-bind (bkL-set a1) (lambda (%v59) (tac-return (list 'ax_mp %v59 'ir_pairNeCz)))) (lambda (%v60) (tac-return (list 'La1i %v60)))) (lambda (%v61) (tac-return (list 'sylc 'absurd %v61 p)))) (lambda (%v62) (tac-return (list 'clash %v62))))))
							((and (mm1-pair? %m44) (mm1-pair? (car %m44)) (mm1-equal? (car (car %m44)) 'cz) (mm1-null? (cdr (car %m44))) (mm1-pair? (cdr %m44)) (mm1-pair? (car (cdr %m44))) (mm1-equal? (car (car (cdr %m44))) 'ir_pair) (mm1-pair? (cdr (car (cdr %m44)))) (mm1-pair? (cdr (cdr (car (cdr %m44))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m44)))))) (mm1-null? (cdr (cdr %m44))))
								(let* ((c1 (car (cdr (car (cdr %m44)))))) (tac-bind (tac-bind (tac-bind (tac-bind (bkL-set c1) (lambda (%v63) (tac-return (list 'ax_mp %v63 'ir_pairNeCz)))) (lambda (%v64) (tac-return (list 'La1i %v64)))) (lambda (%v65) (tac-return (list 'sylc 'absurd %v65 (list 'opsSym p))))) (lambda (%v66) (tac-return (list 'clash %v66))))))
							((and (mm1-pair? %m44) (mm1-pair? (car %m44)) (mm1-equal? (car (car %m44)) 'cv) (mm1-pair? (cdr (car %m44))) (mm1-null? (cdr (cdr (car %m44)))) (mm1-pair? (cdr %m44)) (mm1-pair? (car (cdr %m44))) (mm1-equal? (car (car (cdr %m44))) 'cv) (mm1-pair? (cdr (car (cdr %m44)))) (mm1-null? (cdr (cdr (car (cdr %m44))))) (mm1-null? (cdr (cdr %m44))))
								(let* ((x (car (cdr (car %m44)))) (y (car (cdr (car (cdr %m44)))))) (tac-return (if (mm1-equal? x y) '(ok ()) (list 'ok (list (list x y p)))))))
							(#true (tac-return '(ok ()))) (else (mm1-error "match: no arm matches" %m44)))))))
		(define (bkL-val e)
			(let ((%m66 e))
				(cond ((and (mm1-pair? %m66) (mm1-equal? (car %m66) 'mz) (mm1-null? (cdr %m66))) 0)
					((and (mm1-pair? %m66) (mm1-equal? (car %m66) 'u1) (mm1-null? (cdr %m66))) 1)
					((and (mm1-pair? %m66) (mm1-equal? (car %m66) 'u2) (mm1-null? (cdr %m66))) 2)
					((and (mm1-pair? %m66) (mm1-equal? (car %m66) 'u4) (mm1-null? (cdr %m66))) 4)
					((and (mm1-pair? %m66) (mm1-equal? (car %m66) 'u8) (mm1-null? (cdr %m66))) 8)
					((and (mm1-pair? %m66) (mm1-equal? (car %m66) 'Tb0) (mm1-pair? (cdr %m66))
							(mm1-null? (cdr (cdr %m66))))
						(let* ((a (car (cdr %m66))))
							(begin (define v (bkL-val a)) (if (mm1-truthy v) (* 2 v) #false))))
					((and (mm1-pair? %m66) (mm1-equal? (car %m66) 'Tb1) (mm1-pair? (cdr %m66))
							(mm1-null? (cdr (cdr %m66))))
						(let* ((a (car (cdr %m66))))
							(begin (define v (bkL-val a)) (if (mm1-truthy v) (+ (* 2 v) 1) #false))))
					(#true #false) (else (error "match: no arm matches" %m66)))))
		(define (bkL-other atoms s pred)
			(if (mm1-null? atoms) #false
				(begin (define t (car atoms))
					(if (mm1-truthy (if (mm1-equal? (mm1-nth 1 t) s) #false (pred (car t)))) t
						(bkL-other (cdr atoms) s pred)))))
		(define (bkL-other%m atoms s pred)
			(mm1-lazy
				(if (mm1-null? atoms) (tac-return #false)
					(let ((t (car atoms)))
						(tac-bind
							(if (mm1-equal? (mm1-nth 1 t) s) (tac-return #false) (mm1-call pred (car t)))
							(lambda (%v68)
								(if (mm1-truthy %v68) (tac-return t) (bkL-other%m (cdr atoms) s pred))))))))
		(define (bkL-eqv v w eqs)
			(if (mm1-null? eqs) #false
				(begin (define t (car eqs))
					(if (mm1-truthy (if (mm1-equal? (car t) v) (mm1-equal? (mm1-nth 1 t) w) #false))
						(mm1-nth 2 t) (bkL-eqv v w (cdr eqs))))))
		# a new atom `f` of side `s` (1 or 2) against the atoms of the other side
		# jump-argument phases: `('o S)` is `2 S + 1`, `('e S)` is `2 S + 2`, `('f N)` is `4 N + 1`, `('n v)` a numeral
		(define-values (bkL-check bkL-qc bkL-nz bkL-jq)
			(letrec
				((bkL-check
						(lambda (f s p atoms eqs)
							(mm1-lazy
								(let ((%m75 f)) (cond ((and (mm1-pair? %m75) (mm1-equal? (car %m75) 'wceq) (mm1-pair? (cdr %m75)) (mm1-pair? (car (cdr %m75))) (mm1-equal? (car (car (cdr %m75))) 'bk_node) (mm1-pair? (cdr (cdr %m75))) (mm1-null? (cdr (cdr (cdr %m75))))) (let* ((Y (car (cdr (cdr %m75))))) (let ((o (bkL-other atoms s (lambda (g) (let ((%m76 g)) (cond ((and (mm1-pair? %m76) (mm1-equal? (car %m76) 'wceq) (mm1-pair? (cdr %m76)) (mm1-pair? (car (cdr %m76))) (mm1-equal? (car (car (cdr %m76))) 'bk_node) (mm1-pair? (cdr (cdr %m76))) (mm1-null? (cdr (cdr (cdr %m76))))) #true) (#true #false) (else (error "match: no arm matches" %m76)))))))) (if (mm1-truthy o) (let ((%m77 (car o))) (cond ((and (mm1-pair? %m77) (mm1-equal? (car %m77) 'wceq) (mm1-pair? (cdr %m77)) (mm1-pair? (cdr (cdr %m77))) (mm1-null? (cdr (cdr (cdr %m77))))) (let* ((Y2 (car (cdr (cdr %m77))))) (if (mm1-equal? s 2) (bkL-tu Y2 Y (list 'sylc 'ir_eqtr3 (mm1-nth 2 o) p)) (bkL-tu Y Y2 (list 'sylc 'ir_eqtr3 p (mm1-nth 2 o)))))) (else (mm1-error "match: no arm matches" %m77)))) (tac-return '(ok ())))))) ((and (mm1-pair? %m75) (mm1-equal? (car %m75) 'wceq) (mm1-pair? (cdr %m75)) (mm1-pair? (car (cdr %m75))) (mm1-equal? (car (car (cdr %m75))) 'cv) (mm1-pair? (cdr (car (cdr %m75)))) (mm1-null? (cdr (cdr (car (cdr %m75))))) (mm1-pair? (cdr (cdr %m75))) (mm1-null? (cdr (cdr (cdr %m75))))) (let* ((v (car (cdr (car (cdr %m75))))) (Y (car (cdr (cdr %m75))))) (let ((o (bkL-other atoms s (lambda (g) (let ((%m78 g)) (cond ((and (mm1-pair? %m78) (mm1-equal? (car %m78) 'wceq) (mm1-pair? (cdr %m78)) (mm1-pair? (car (cdr %m78))) (mm1-equal? (car (car (cdr %m78))) 'cv) (mm1-pair? (cdr (car (cdr %m78)))) (mm1-null? (cdr (cdr (car (cdr %m78))))) (mm1-pair? (cdr (cdr %m78))) (mm1-null? (cdr (cdr (cdr %m78))))) (let* ((w (car (cdr (car (cdr %m78)))))) (if (mm1-truthy (if (mm1-equal? s 2) (bkL-eqv w v eqs) (bkL-eqv v w eqs))) #true #false))) (#true #false) (else (error "match: no arm matches" %m78)))))))) (if (mm1-truthy o) (let ((%m79 (car o))) (cond ((and (mm1-pair? %m79) (mm1-equal? (car %m79) 'wceq) (mm1-pair? (cdr %m79)) (mm1-pair? (car (cdr %m79))) (mm1-equal? (car (car (cdr %m79))) 'cv) (mm1-pair? (cdr (car (cdr %m79)))) (mm1-null? (cdr (cdr (car (cdr %m79))))) (mm1-pair? (cdr (cdr %m79))) (mm1-null? (cdr (cdr (cdr %m79))))) (let* ((w (car (cdr (car (cdr %m79))))) (Y2 (car (cdr (cdr %m79))))) (if (mm1-equal? s 2) (bkL-tu Y2 Y (list 'mEqTrd (list 'opsSym (mm1-nth 2 o)) (list 'mEqTrd (bkL-eqv w v eqs) p))) (bkL-tu Y Y2 (list 'mEqTrd (list 'opsSym p) (list 'mEqTrd (bkL-eqv v w eqs) (mm1-nth 2 o))))))) (else (mm1-error "match: no arm matches" %m79)))) (tac-return '(ok ())))))) ((and (mm1-pair? %m75) (mm1-equal? (car %m75) 'wceq) (mm1-pair? (cdr %m75)) (mm1-equal? (car (cdr %m75)) 'Q) (mm1-pair? (cdr (cdr %m75))) (mm1-null? (cdr (cdr (cdr %m75))))) (let* ((Y (car (cdr (cdr %m75))))) (let ((o (bkL-other atoms s (lambda (g) (let ((%m80 g)) (cond ((and (mm1-pair? %m80) (mm1-equal? (car %m80) 'wceq) (mm1-pair? (cdr %m80)) (mm1-equal? (car (cdr %m80)) 'Q) (mm1-pair? (cdr (cdr %m80))) (mm1-null? (cdr (cdr (cdr %m80))))) #true) (#true #false) (else (error "match: no arm matches" %m80)))))))) (if (mm1-truthy o) (let ((%m81 (car o))) (cond ((and (mm1-pair? %m81) (mm1-equal? (car %m81) 'wceq) (mm1-pair? (cdr %m81)) (mm1-pair? (cdr (cdr %m81))) (mm1-null? (cdr (cdr (cdr %m81))))) (let* ((Y2 (car (cdr (cdr %m81))))) (let ((y1 (if (mm1-equal? s 2) Y2 Y))) (let ((y2 (if (mm1-equal? s 2) Y Y2))) (let ((v1 (bkL-val y1))) (let ((v2 (bkL-val y2))) (let ((p1 (if (mm1-equal? s 2) (mm1-nth 2 o) p))) (let ((p2 (if (mm1-equal? s 2) p (mm1-nth 2 o)))) (if (mm1-truthy v1) (if (mm1-truthy v2) (tac-return (if (mm1-equal? v1 v2) '(ok ()) (list 'clash (list 'sylc 'absurd (list 'La1i (bkM-ne v1 v2)) (list 'sylc 'ir_eqtr3 p1 p2))))) (bkL-jq y1 y2 p1 p2 atoms eqs)) (bkL-jq y1 y2 p1 p2 atoms eqs)))))))))) (else (mm1-error "match: no arm matches" %m81)))) (tac-return '(ok ())))))) (#true (tac-return '(ok ()))) (else (mm1-error "match: no arm matches" %m75)))))))
					(bkL-qc
						(lambda (y)
							(let ((%m82 y))
								(cond ((and (mm1-pair? %m82) (mm1-equal? (car %m82) 'pAdd) (mm1-pair? (cdr %m82)) (mm1-pair? (car (cdr %m82))) (mm1-equal? (car (car (cdr %m82))) 'pMul) (mm1-pair? (cdr (car (cdr %m82)))) (mm1-pair? (car (cdr (car (cdr %m82))))) (mm1-equal? (car (car (cdr (car (cdr %m82))))) 'u2) (mm1-null? (cdr (car (cdr (car (cdr %m82)))))) (mm1-pair? (cdr (cdr (car (cdr %m82))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m82)))))) (mm1-pair? (cdr (cdr %m82))) (mm1-pair? (car (cdr (cdr %m82)))) (mm1-equal? (car (car (cdr (cdr %m82)))) 'u1) (mm1-null? (cdr (car (cdr (cdr %m82))))) (mm1-null? (cdr (cdr (cdr %m82))))) (let* ((S (car (cdr (cdr (car (cdr %m82))))))) (list 'o S))) ((and (mm1-pair? %m82) (mm1-equal? (car %m82) 'pAdd) (mm1-pair? (cdr %m82)) (mm1-pair? (car (cdr %m82))) (mm1-equal? (car (car (cdr %m82))) 'pMul) (mm1-pair? (cdr (car (cdr %m82)))) (mm1-pair? (car (cdr (car (cdr %m82))))) (mm1-equal? (car (car (cdr (car (cdr %m82))))) 'u2) (mm1-null? (cdr (car (cdr (car (cdr %m82)))))) (mm1-pair? (cdr (cdr (car (cdr %m82))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m82)))))) (mm1-pair? (cdr (cdr %m82))) (mm1-pair? (car (cdr (cdr %m82)))) (mm1-equal? (car (car (cdr (cdr %m82)))) 'u2) (mm1-null? (cdr (car (cdr (cdr %m82))))) (mm1-null? (cdr (cdr (cdr %m82))))) (let* ((S (car (cdr (cdr (car (cdr %m82))))))) (list 'e S))) ((and (mm1-pair? %m82) (mm1-equal? (car %m82) 'pAdd) (mm1-pair? (cdr %m82)) (mm1-pair? (car (cdr %m82))) (mm1-equal? (car (car (cdr %m82))) 'pMul) (mm1-pair? (cdr (car (cdr %m82)))) (mm1-pair? (car (cdr (car (cdr %m82))))) (mm1-equal? (car (car (cdr (car (cdr %m82))))) 'u4) (mm1-null? (cdr (car (cdr (car (cdr %m82)))))) (mm1-pair? (cdr (cdr (car (cdr %m82))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m82)))))) (mm1-pair? (cdr (cdr %m82))) (mm1-pair? (car (cdr (cdr %m82)))) (mm1-equal? (car (car (cdr (cdr %m82)))) 'u1) (mm1-null? (cdr (car (cdr (cdr %m82))))) (mm1-null? (cdr (cdr (cdr %m82))))) (let* ((N (car (cdr (cdr (car (cdr %m82))))))) (list 'f N))) (#true (list 'n (bkL-val y))) (else (error "match: no arm matches" %m82))))))
					(bkL-nz
						(lambda (c)
							(let ((%m83 c))
								(cond ((and (mm1-pair? %m83) (mm1-equal? (car %m83) 'o) (mm1-pair? (cdr %m83)) (mm1-null? (cdr (cdr %m83)))) 'bkL_nzO) ((and (mm1-pair? %m83) (mm1-equal? (car %m83) 'e) (mm1-pair? (cdr %m83)) (mm1-null? (cdr (cdr %m83)))) 'bkL_nzE) ((and (mm1-pair? %m83) (mm1-equal? (car %m83) 'f) (mm1-pair? (cdr %m83)) (mm1-null? (cdr (cdr %m83)))) 'bkL_nz5) (else (error "match: no arm matches" %m83))))))
					(bkL-jq
						(lambda (y1 y2 p1 p2 atoms eqs)
							(mm1-lazy
								(let ((vs2 (map (lambda (t) (list (mm1-nth 1 t) (list 'opsSym (mm1-nth 2 t)))) eqs))) (let ((al (map (lambda (t) (list (mm1-nth 1 t) (car t))) eqs))) (tac-bind (tac-bind (bkLc-c bkLc-tab y2 vs2) (lambda (%v179) (tac-return (list 'mEqTrd (list 'sylc 'ir_eqtr3 p1 p2) %v179)))) (lambda (E12) (letrec ((rng (lambda (t) (mm1-lazy (let ((o (bkL-other atoms 0 (lambda (g) (let ((%m183 g)) (cond ((and (mm1-pair? %m183) (mm1-equal? (car %m183) 'word_below) (mm1-pair? (cdr %m183)) (mm1-pair? (cdr (cdr %m183))) (mm1-null? (cdr (cdr (cdr %m183))))) (let* ((u (car (cdr (cdr %m183))))) (mm1-equal? u t))) (#true #false) (else (error "match: no arm matches" %m183)))))))) (let ((%m184 (car o))) (cond ((and (mm1-pair? %m184) (mm1-equal? (car %m184) 'word_below) (mm1-pair? (cdr %m184)) (mm1-pair? (cdr (cdr %m184))) (mm1-null? (cdr (cdr (cdr %m184))))) (let* ((Nt (car (cdr %m184)))) (if (mm1-equal? (mm1-nth 1 o) 1) (tac-return (mm1-nth 2 o)) (tac-bind (tac-bind (bkLc-c bkLc-tab Nt vs2) (lambda (%v186) (tac-return (list 'Lsyl 'xBelowBound %v186)))) (lambda (%v187) (tac-return (list 'mpbid %v187 (mm1-nth 2 o)))))))) (else (mm1-error "match: no arm matches" %m184))))))))) (letrec ((snat (lambda (S) (mm1-lazy (let ((%m189 S)) (cond ((and (mm1-pair? %m189) (mm1-equal? (car %m189) 'cv) (mm1-pair? (cdr %m189)) (mm1-null? (cdr (cdr %m189)))) (let* ((t (car (cdr %m189)))) (tac-bind (rng t) (lambda (%v191) (tac-return (list 'word_belowNat %v191)))))) (#true (tac-return '(La1i (ax_mp bkL_lenNat bkS_TaddNat)))) (else (mm1-error "match: no arm matches" %m189)))))))) (letrec ((seq (lambda (S1 S2 q) (mm1-lazy (let ((%m207 (list S1 S2))) (cond ((and (mm1-pair? %m207) (mm1-pair? (car %m207)) (mm1-equal? (car (car %m207)) 'cv) (mm1-pair? (cdr (car %m207))) (mm1-null? (cdr (cdr (car %m207)))) (mm1-pair? (cdr %m207)) (mm1-pair? (car (cdr %m207))) (mm1-equal? (car (car (cdr %m207))) 'cv) (mm1-pair? (cdr (car (cdr %m207)))) (mm1-null? (cdr (cdr (car (cdr %m207))))) (mm1-null? (cdr (cdr %m207)))) (let* ((t1 (car (cdr (car %m207)))) (t2 (car (cdr (car (cdr %m207)))))) (tac-return (list 'ok (list (list t1 t2 q)))))) ((and (mm1-pair? %m207) (mm1-pair? (car %m207)) (mm1-equal? (car (car %m207)) 'pAdd) (mm1-pair? (cdr (car %m207))) (mm1-pair? (cdr (cdr (car %m207)))) (mm1-pair? (car (cdr (cdr (car %m207))))) (mm1-equal? (car (car (cdr (cdr (car %m207))))) 'cv) (mm1-pair? (cdr (car (cdr (cdr (car %m207)))))) (mm1-null? (cdr (cdr (car (cdr (cdr (car %m207))))))) (mm1-null? (cdr (cdr (cdr (car %m207))))) (mm1-pair? (cdr %m207)) (mm1-pair? (car (cdr %m207))) (mm1-equal? (car (car (cdr %m207))) 'pAdd) (mm1-pair? (cdr (car (cdr %m207)))) (mm1-pair? (cdr (cdr (car (cdr %m207))))) (mm1-pair? (car (cdr (cdr (car (cdr %m207)))))) (mm1-equal? (car (car (cdr (cdr (car (cdr %m207)))))) 'cv) (mm1-pair? (cdr (car (cdr (cdr (car (cdr %m207))))))) (mm1-null? (cdr (cdr (car (cdr (cdr (car (cdr %m207)))))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m207)))))) (mm1-null? (cdr (cdr %m207)))) (let* ((t1 (car (cdr (car (cdr (cdr (car %m207))))))) (t2 (car (cdr (car (cdr (cdr (car (cdr %m207))))))))) (tac-bind (tac-bind (tac-bind (tac-bind (snat (list 'cv t1)) (lambda (%v209) (tac-bind (snat (list 'cv t2)) (lambda (%v210) (tac-return (list 'wrLe_cancelD %v209 %v210 '(La1i bkL_lenNat) q)))))) (lambda (%v211) (tac-return (list t1 t2 %v211)))) (lambda (%v212) (tac-return (list %v212)))) (lambda (%v213) (tac-return (list 'ok %v213)))))) ((and (mm1-pair? %m207) (mm1-pair? (car %m207)) (mm1-equal? (car (car %m207)) 'cv) (mm1-pair? (cdr (car %m207))) (mm1-null? (cdr (cdr (car %m207)))) (mm1-pair? (cdr %m207)) (mm1-pair? (car (cdr %m207))) (mm1-equal? (car (car (cdr %m207))) 'pAdd) (mm1-pair? (cdr (car (cdr %m207)))) (mm1-pair? (cdr (cdr (car (cdr %m207))))) (mm1-pair? (car (cdr (cdr (car (cdr %m207)))))) (mm1-equal? (car (car (cdr (cdr (car (cdr %m207)))))) 'cv) (mm1-pair? (cdr (car (cdr (cdr (car (cdr %m207))))))) (mm1-null? (cdr (cdr (car (cdr (cdr (car (cdr %m207)))))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m207)))))) (mm1-null? (cdr (cdr %m207)))) (let* ((t1 (car (cdr (car %m207)))) (t2 (car (cdr (car (cdr (cdr (car (cdr %m207))))))))) (tac-bind (tac-bind (snat S1) (lambda (%v215) (tac-bind (snat (list 'cv t2)) (lambda (%v216) (tac-bind (tac-bind (rng t1) (lambda (%v214) (tac-return (list 'Lsyl 'anr %v214)))) (lambda (%v217) (tac-return (list 'word_noUp %v215 %v216 %v217 (list 'opsSym q))))))))) (lambda (%v218) (tac-return (list 'clash %v218)))))) ((and (mm1-pair? %m207) (mm1-pair? (car %m207)) (mm1-equal? (car (car %m207)) 'pAdd) (mm1-pair? (cdr (car %m207))) (mm1-pair? (cdr (cdr (car %m207)))) (mm1-pair? (car (cdr (cdr (car %m207))))) (mm1-equal? (car (car (cdr (cdr (car %m207))))) 'cv) (mm1-pair? (cdr (car (cdr (cdr (car %m207)))))) (mm1-null? (cdr (cdr (car (cdr (cdr (car %m207))))))) (mm1-null? (cdr (cdr (cdr (car %m207))))) (mm1-pair? (cdr %m207)) (mm1-pair? (car (cdr %m207))) (mm1-equal? (car (car (cdr %m207))) 'cv) (mm1-pair? (cdr (car (cdr %m207)))) (mm1-null? (cdr (cdr (car (cdr %m207))))) (mm1-null? (cdr (cdr %m207)))) (let* ((t1 (car (cdr (car (cdr (cdr (car %m207))))))) (t2 (car (cdr (car (cdr %m207)))))) (tac-bind (tac-bind (snat S2) (lambda (%v220) (tac-bind (snat (list 'cv t1)) (lambda (%v221) (tac-bind (tac-bind (rng t2) (lambda (%v219) (tac-return (list 'Lsyl 'anr %v219)))) (lambda (%v222) (tac-return (list 'word_noUp %v220 %v221 %v222 q)))))))) (lambda (%v223) (tac-return (list 'clash %v223)))))) (else (mm1-error "match: no arm matches" %m207)))))))) (letrec ((s5 (lambda (S q) (mm1-lazy (let ((%m237 S)) (cond ((and (mm1-pair? %m237) (mm1-equal? (car %m237) 'cv) (mm1-pair? (cdr %m237)) (mm1-null? (cdr (cdr %m237)))) (let* ((t (car (cdr %m237)))) (tac-bind (tac-bind (snat S) (lambda (%v240) (tac-bind (tac-bind (rng t) (lambda (%v239) (tac-return (list 'Lsyl 'anr %v239)))) (lambda (%v241) (tac-return (list 'word_noUp %v240 '(La1i bkL_lenNat) %v241 (list 'opsSym q))))))) (lambda (%v242) (tac-return (list 'clash %v242)))))) ((and (mm1-pair? %m237) (mm1-equal? (car %m237) 'pAdd) (mm1-pair? (cdr %m237)) (mm1-pair? (cdr (cdr %m237))) (mm1-pair? (car (cdr (cdr %m237)))) (mm1-equal? (car (car (cdr (cdr %m237)))) 'cv) (mm1-pair? (cdr (car (cdr (cdr %m237))))) (mm1-null? (cdr (cdr (car (cdr (cdr %m237)))))) (mm1-null? (cdr (cdr (cdr %m237))))) (let* ((t (car (cdr (car (cdr (cdr %m237))))))) (tac-bind (tac-bind (tac-bind (snat (list 'cv t)) (lambda (%v243) (tac-return (list 'Lsyl 'ordIrrefl %v243)))) (lambda (%v249) (tac-bind (tac-bind (tac-bind (tac-bind (snat (list 'cv t)) (lambda (%v244) (tac-return (list 'wrLe_cancelD %v244 '(La1i bkL_lenNat) '(La1i bkL_lenNat) q)))) (lambda (%v245) (tac-return (list 'Lsyl 'ordLtCongR %v245)))) (lambda (%v247) (tac-bind (tac-bind (rng t) (lambda (%v246) (tac-return (list 'Lsyl 'anr %v246)))) (lambda (%v248) (tac-return (list 'mpbird %v247 %v248)))))) (lambda (%v250) (tac-return (list 'sylc 'absurd %v249 %v250)))))) (lambda (%v251) (tac-return (list 'clash %v251)))))) (else (mm1-error "match: no arm matches" %m237)))))))) (let ((%m251 (list (bkL-qc y1) (bkL-qc (sem-subst y2 al))))) (cond ((and (mm1-pair? %m251) (mm1-pair? (car %m251)) (mm1-equal? (car (car %m251)) 'n) (mm1-pair? (cdr (car %m251))) (mm1-equal? (car (cdr (car %m251))) 0) (mm1-null? (cdr (cdr (car %m251)))) (mm1-pair? (cdr %m251)) (mm1-null? (cdr (cdr %m251)))) (let* ((c (car (cdr %m251)))) (tac-return (list 'clash (list 'sylc 'absurd (list 'La1i (bkL-nz c)) (list 'opsSym E12)))))) ((and (mm1-pair? %m251) (mm1-pair? (cdr %m251)) (mm1-pair? (car (cdr %m251))) (mm1-equal? (car (car (cdr %m251))) 'n) (mm1-pair? (cdr (car (cdr %m251)))) (mm1-equal? (car (cdr (car (cdr %m251)))) 0) (mm1-null? (cdr (cdr (car (cdr %m251))))) (mm1-null? (cdr (cdr %m251)))) (let* ((c (car %m251))) (tac-return (list 'clash (list 'sylc 'absurd (list 'La1i (bkL-nz c)) E12))))) ((and (mm1-pair? %m251) (mm1-pair? (car %m251)) (mm1-equal? (car (car %m251)) 'o) (mm1-pair? (cdr (car %m251))) (mm1-null? (cdr (cdr (car %m251)))) (mm1-pair? (cdr %m251)) (mm1-pair? (car (cdr %m251))) (mm1-equal? (car (car (cdr %m251))) 'o) (mm1-pair? (cdr (car (cdr %m251)))) (mm1-null? (cdr (cdr (car (cdr %m251))))) (mm1-null? (cdr (cdr %m251)))) (let* ((S1 (car (cdr (car %m251)))) (S2 (car (cdr (car (cdr %m251)))))) (tac-bind (tac-bind (snat S1) (lambda (%v253) (tac-bind (snat S2) (lambda (%v254) (tac-return (list 'bkS_Tsyl3 'bkL_jOO %v253 %v254 E12)))))) (lambda (%v255) (seq S1 S2 %v255))))) ((and (mm1-pair? %m251) (mm1-pair? (car %m251)) (mm1-equal? (car (car %m251)) 'e) (mm1-pair? (cdr (car %m251))) (mm1-null? (cdr (cdr (car %m251)))) (mm1-pair? (cdr %m251)) (mm1-pair? (car (cdr %m251))) (mm1-equal? (car (car (cdr %m251))) 'e) (mm1-pair? (cdr (car (cdr %m251)))) (mm1-null? (cdr (cdr (car (cdr %m251))))) (mm1-null? (cdr (cdr %m251)))) (let* ((S1 (car (cdr (car %m251)))) (S2 (car (cdr (car (cdr %m251)))))) (tac-bind (tac-bind (snat S1) (lambda (%v256) (tac-bind (snat S2) (lambda (%v257) (tac-return (list 'bkS_Tsyl3 'bkL_jEE %v256 %v257 E12)))))) (lambda (%v258) (seq S1 S2 %v258))))) ((and (mm1-pair? %m251) (mm1-pair? (car %m251)) (mm1-equal? (car (car %m251)) 'o) (mm1-pair? (cdr (car %m251))) (mm1-null? (cdr (cdr (car %m251)))) (mm1-pair? (cdr %m251)) (mm1-pair? (car (cdr %m251))) (mm1-equal? (car (car (cdr %m251))) 'e) (mm1-pair? (cdr (car (cdr %m251)))) (mm1-null? (cdr (cdr (car (cdr %m251))))) (mm1-null? (cdr (cdr %m251)))) (let* ((S1 (car (cdr (car %m251)))) (S2 (car (cdr (car (cdr %m251)))))) (tac-bind (tac-bind (snat S1) (lambda (%v259) (tac-bind (snat S2) (lambda (%v260) (tac-return (list 'bkS_Tsyl3 'bkL_jOE %v259 %v260 E12)))))) (lambda (%v261) (tac-return (list 'clash %v261)))))) ((and (mm1-pair? %m251) (mm1-pair? (car %m251)) (mm1-equal? (car (car %m251)) 'e) (mm1-pair? (cdr (car %m251))) (mm1-null? (cdr (cdr (car %m251)))) (mm1-pair? (cdr %m251)) (mm1-pair? (car (cdr %m251))) (mm1-equal? (car (car (cdr %m251))) 'o) (mm1-pair? (cdr (car (cdr %m251)))) (mm1-null? (cdr (cdr (car (cdr %m251))))) (mm1-null? (cdr (cdr %m251)))) (let* ((S1 (car (cdr (car %m251)))) (S2 (car (cdr (car (cdr %m251)))))) (tac-bind (tac-bind (snat S2) (lambda (%v262) (tac-bind (snat S1) (lambda (%v263) (tac-return (list 'bkS_Tsyl3 'bkL_jOE %v262 %v263 (list 'opsSym E12))))))) (lambda (%v264) (tac-return (list 'clash %v264)))))) ((and (mm1-pair? %m251) (mm1-pair? (car %m251)) (mm1-equal? (car (car %m251)) 'o) (mm1-pair? (cdr (car %m251))) (mm1-null? (cdr (cdr (car %m251)))) (mm1-pair? (cdr %m251)) (mm1-pair? (car (cdr %m251))) (mm1-equal? (car (car (cdr %m251))) 'f) (mm1-pair? (cdr (car (cdr %m251)))) (mm1-null? (cdr (cdr (car (cdr %m251))))) (mm1-null? (cdr (cdr %m251)))) (let* ((S (car (cdr (car %m251))))) (tac-bind (tac-bind (snat S) (lambda (%v265) (tac-return (list 'bkS_Tsyl3 'bkL_jO5 %v265 '(La1i bkL_lenNat) E12)))) (lambda (%v266) (s5 S %v266))))) ((and (mm1-pair? %m251) (mm1-pair? (car %m251)) (mm1-equal? (car (car %m251)) 'f) (mm1-pair? (cdr (car %m251))) (mm1-null? (cdr (cdr (car %m251)))) (mm1-pair? (cdr %m251)) (mm1-pair? (car (cdr %m251))) (mm1-equal? (car (car (cdr %m251))) 'o) (mm1-pair? (cdr (car (cdr %m251)))) (mm1-null? (cdr (cdr (car (cdr %m251))))) (mm1-null? (cdr (cdr %m251)))) (let* ((S (car (cdr (car (cdr %m251)))))) (tac-bind (tac-bind (snat S) (lambda (%v267) (tac-return (list 'bkS_Tsyl3 'bkL_jO5 %v267 '(La1i bkL_lenNat) (list 'opsSym E12))))) (lambda (%v268) (s5 S %v268))))) ((and (mm1-pair? %m251) (mm1-pair? (car %m251)) (mm1-equal? (car (car %m251)) 'e) (mm1-pair? (cdr (car %m251))) (mm1-null? (cdr (cdr (car %m251)))) (mm1-pair? (cdr %m251)) (mm1-pair? (car (cdr %m251))) (mm1-equal? (car (car (cdr %m251))) 'f) (mm1-pair? (cdr (car (cdr %m251)))) (mm1-null? (cdr (cdr (car (cdr %m251))))) (mm1-null? (cdr (cdr %m251)))) (let* ((S (car (cdr (car %m251))))) (tac-bind (tac-bind (snat S) (lambda (%v269) (tac-return (list 'bkS_Tsyl3 'bkL_jE5 %v269 '(La1i bkL_lenNat) E12)))) (lambda (%v270) (tac-return (list 'clash %v270)))))) ((and (mm1-pair? %m251) (mm1-pair? (car %m251)) (mm1-equal? (car (car %m251)) 'f) (mm1-pair? (cdr (car %m251))) (mm1-null? (cdr (cdr (car %m251)))) (mm1-pair? (cdr %m251)) (mm1-pair? (car (cdr %m251))) (mm1-equal? (car (car (cdr %m251))) 'e) (mm1-pair? (cdr (car (cdr %m251)))) (mm1-null? (cdr (cdr (car (cdr %m251))))) (mm1-null? (cdr (cdr %m251)))) (let* ((S (car (cdr (car (cdr %m251)))))) (tac-bind (tac-bind (snat S) (lambda (%v271) (tac-return (list 'bkS_Tsyl3 'bkL_jE5 %v271 '(La1i bkL_lenNat) (list 'opsSym E12))))) (lambda (%v272) (tac-return (list 'clash %v272)))))) (#true (tac-return '(ok ()))) (else (mm1-error "match: no arm matches" %m251))))))))))))))))
				(values bkL-check bkL-qc bkL-nz bkL-jq)))
		(define (bkL-lift3 l) (map (lambda (t) (list (car t) (mm1-nth 1 t) (list 'anwl (mm1-nth 2 t)))) l))
		(define (bkL-leaf atoms eqs)
			(mm1-lazy
				(let
					((o1
							(bkL-other atoms 2
								(lambda (g) (let ((%m277 g)) (cond ((and (mm1-pair? %m277) (mm1-equal? (car %m277) 'wceq) (mm1-pair? (cdr %m277)) (mm1-equal? (car (cdr %m277)) 'E) (mm1-pair? (cdr (cdr %m277))) (mm1-null? (cdr (cdr (cdr %m277))))) #true) (#true #false) (else (error "match: no arm matches" %m277))))))))
					(let
						((o2
								(bkL-other atoms 1 (lambda (g) (let ((%m278 g)) (cond ((and (mm1-pair? %m278) (mm1-equal? (car %m278) 'wceq) (mm1-pair? (cdr %m278)) (mm1-equal? (car (cdr %m278)) 'E2) (mm1-pair? (cdr (cdr %m278))) (mm1-null? (cdr (cdr (cdr %m278))))) #true) (#true #false) (else (error "match: no arm matches" %m278))))))))
						(let ((%m279 (list (car o1) (car o2))))
							(cond
								((and (mm1-pair? %m279) (mm1-pair? (car %m279)) (mm1-equal? (car (car %m279)) 'wceq) (mm1-pair? (cdr (car %m279))) (mm1-pair? (cdr (cdr (car %m279)))) (mm1-null? (cdr (cdr (cdr (car %m279))))) (mm1-pair? (cdr %m279)) (mm1-pair? (car (cdr %m279))) (mm1-equal? (car (car (cdr %m279))) 'wceq) (mm1-pair? (cdr (car (cdr %m279)))) (mm1-pair? (cdr (cdr (car (cdr %m279))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m279)))))) (mm1-null? (cdr (cdr %m279)))) (let* ((V1 (car (cdr (cdr (car %m279))))) (V2 (car (cdr (cdr (car (cdr %m279))))))) (begin (if (mm1-equal? (car V1) (car V2)) #true (error (string-append "bkL-leaf: slot templates differ " (mm1-string (map car atoms))))) (tac-bind (tac-bind (bkLc-c bkLc-tab V1 (map (lambda (t) (list (car t) (mm1-nth 2 t))) eqs)) (lambda (%v281) (tac-return (list 'mEqTrd %v281 (list 'opsSym (mm1-nth 2 o2)))))) (lambda (%v282) (tac-return (list 'mEqTrd (mm1-nth 2 o1) %v282)))))))
								(else (mm1-error "match: no arm matches" %m279))))))))
		# proves `G -> f1 -> .. -> fn -> E = E2` for the pending `(f s)`; `G` holds only atoms
		(define (bkL-dc pend atoms eqs)
			(mm1-lazy
				(if (mm1-null? pend) (bkL-leaf atoms eqs)
					(let ((t (car pend)))
						(let ((s (mm1-nth 1 t)))
							(let ((rest (cdr pend)))
								(let ((%m289 (car t))) (cond ((and (mm1-pair? %m289) (mm1-equal? (car %m289) 'wa) (mm1-pair? (cdr %m289)) (mm1-pair? (cdr (cdr %m289))) (mm1-null? (cdr (cdr (cdr %m289))))) (let* ((a (car (cdr %m289))) (b (car (cdr (cdr %m289))))) (tac-bind (bkL-dc (cons (list a s) (cons (list b s) rest)) atoms eqs) (lambda (%v291) (tac-return (list 'bkL_cd %v291)))))) ((and (mm1-pair? %m289) (mm1-equal? (car %m289) 'or) (mm1-pair? (cdr %m289)) (mm1-pair? (cdr (cdr %m289))) (mm1-null? (cdr (cdr (cdr %m289))))) (let* ((a (car (cdr %m289))) (b (car (cdr (cdr %m289))))) (tac-bind (bkL-dc (cons (list a s) rest) atoms eqs) (lambda (%v292) (tac-bind (bkL-dc (cons (list b s) rest) atoms eqs) (lambda (%v293) (tac-return (list 'eord %v292 %v293)))))))) ((and (mm1-pair? %m289) (mm1-equal? (car %m289) 'wex) (mm1-pair? (cdr %m289)) (mm1-pair? (cdr (cdr %m289))) (mm1-null? (cdr (cdr (cdr %m289))))) (let* ((x (car (cdr %m289))) (a (car (cdr (cdr %m289))))) (tac-bind (bkL-dc (cons (list a s) rest) atoms eqs) (lambda (%v294) (tac-return (list '!! 'opsElim x %v294)))))) (#true (let* ((f %m289)) (let ((la (bkL-lift3 atoms))) (let ((le (bkL-lift3 eqs))) (tac-bind (tac-bind (bkL-check f s 'anr la le) (lambda (%m294) (cond ((and (mm1-pair? %m294) (mm1-equal? (car %m294) 'clash) (mm1-pair? (cdr %m294)) (mm1-null? (cdr (cdr %m294)))) (let* ((pf (car (cdr %m294)))) (tac-return pf))) ((and (mm1-pair? %m294) (mm1-equal? (car %m294) 'ok) (mm1-pair? (cdr %m294)) (mm1-null? (cdr (cdr %m294)))) (let* ((ne (car (cdr %m294)))) (bkL-dc rest (cons (list f s 'anr) la) (sem-app ne le)))) (else (mm1-error "match: no arm matches" %m294))))) (lambda (%v296) (tac-return (list 'exp %v296)))))))) (else (mm1-error "match: no arm matches" %m289))))))))))
		(define (bkL-bvs e acc)
			(let ((%m296 e))
				(cond
					((and (mm1-pair? %m296) (mm1-equal? (car %m296) 'wex) (mm1-pair? (cdr %m296))
							(mm1-pair? (cdr (cdr %m296))) (mm1-null? (cdr (cdr (cdr %m296)))))
						(let* ((x (car (cdr %m296))) (a (car (cdr (cdr %m296)))))
							(bkL-bvs a (if (mm1-truthy (bkL-mem x acc)) acc (cons x acc)))))
					((mm1-pair? %m296)
						(let* ((args (cdr %m296))) (foldl args acc (lambda (ac y) (bkL-bvs y ac)))))
					(#true acc) (else (error "match: no arm matches" %m296)))))
		# h unfolded at args, its dummies named on from counter k (a local map of 'n): bkL-dc reads two binders of
		# one name as one variable, so each unfolding of a proof names its dummies apart, as MM1's run-wide count did
		(define (bkL-unfold h args k)
			(tac-bind (mm1-lookup k 'n 1)
				(lambda (n)
					(tac-bind (sem-unfold-from h args n)
						(lambda (en) (tac-bind (mm1-insert! k 'n (cadr en)) (lambda (%_) (tac-return (car en)))))))))
		(define (bkL-pre e c k)
			(mm1-lazy
				(let ((%m300 e))
					(cond
						((mm1-pair? %m300)
							(let* ((h (car %m300)) (args (cdr %m300)))
								(if (mm1-truthy (bkL-mem h '(bk_mcode bk_jcode bk_ltCode))) (tac-bind (mm1-lookup c h) (lambda (r) (if (mm1-def? r) (tac-return r) (tac-bind (tac-bind (bkL-unfold h args k) (lambda (%v302) (bkL-pre %v302 c k))) (lambda (u) (tac-bind (mm1-insert! c h u) (lambda (%_) (tac-return u)))))))) (tac-bind (mm1-map (mm1-efn (lambda (x) (mm1-lazy (bkL-pre x c k)))) args) (lambda (%v303) (tac-return (cons h %v303)))))))
						(#true (tac-return e)) (else (mm1-error "match: no arm matches" %m300))))))
		# `bk_ins` is functional in the slot: both sides split into equalities, node terms and heads matched as `ir_pair`
		# trees, phases as numerals (`bkL-pre` unfolds `bk_mcode`/`bk_jcode` once per side: their arguments are fixed)
		(theorem F bkL_insFun ((L D J M T Q E E2 class))
			#"bk_ins L D J M T Q E -> bk_ins L D J M T Q E2 -> E = E2"
			(mm1-proof
				(tac-bind (mm1-atom-map!)
					(lambda (k)
						(tac-bind
							(tac-bind (bkL-unfold 'bk_ins '(L D J M T Q E) k)
								(lambda (%v304) (tac-bind (mm1-atom-map!) (lambda (%v305) (bkL-pre %v304 %v305 k)))))
							(lambda (f1)
								(tac-bind
									(tac-bind (bkL-unfold 'bk_ins '(L D J M T Q E2) k)
										(lambda (%v306) (tac-bind (mm1-atom-map!) (lambda (%v307) (bkL-pre %v306 %v307 k)))))
									(lambda (f2)
										(begin (map (lambda (x) (mm1-dummy x 'set)) (bkL-bvs f1 (bkL-bvs f2 '()))) (begin (mm1-set-timeout 60000) (tac-bind (tac-bind (bkL-dc (list (list f1 1) (list f2 2)) '() '()) (lambda (%v308) (mm1-have 'bkL_h (list 'wi '(wtru) (list 'wi f1 (list 'wi f2 '(wceq E E2)))) %v308))) (lambda (%_) (begin (mm1-set-timeout 5000) (mm1-refine '(ax_mp tru bkL_h)))))))))))))))
		(theorem F bkL_idx0 ((L J class)) #"bk_idx L J mz mz mz = bk_bs L J"
			'(ax_mp tru @ mEqTrd
				(Taddeq2d @ mEqTrd (Taddeq2d @ mEqTrd (Dadd02 (La1i bkS_sumNat)) (La1i bkS_sumZero)) @ mEqTrd
					(Dadd02 (La1i bkS_sumNat)) (La1i bkS_sumZero)) (Dadd02 (La1i bkS_sumNat))))
		(theorem F pub bk_idxBlock ((L D j class))
			#"bk_src L D -> pNat j -> paLT j (bk_nb L) -> bk_idx L j mz mz mz = bk_bs L j /\ (paLT mz (ms (bk_n L j)) /\ paLT mz (bk_gl L j mz))"
			(mm1-proof
				(let*
					((ij '(Lsyl anrr anl)) (ee '(Lsyl mZeroBridge anr)) (src '(Lsyl anll anll))
						(lt '(Lsyl anr anll)))
					(with-dummies (aux1 aux2)
						(bkE 3
							`(iand (La1i bkL_idx0)
								(iand (La1i (bkS_NzLtS pTheNat)) (!! opsUseNat i ,(bkA 3 2) (!! opsUseZero e (mpbid (Lsyl ordLtCongR (mEqTrd (Lsyl bkLc_k_bk_gl_1 ,ij) (Lsyl bkLc_k_bk_gl_2 ,ee))) (Lsyl anl (sylc bkL_glEx (sylc bkL_srcBlk ,src (iand (Lsyl anrl anl) (mpbird (Lsyl word_ltCongL ,ij) ,lt))) (iand (Lsyl finiteZero anr) (mpbird (Lsyl word_ltCongL ,ee) (La1i (bkS_NzLtS pTheNat))))))))))))))))
		# The slot table at a node phase
		(theorem F bkL_Eat ((L D class) (i c set) (bound j m t q set))
			#"bytes_at (bk_E L D) i c <-> E. j E. m E. t E. q ((i = bk_idx L j m t q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) m) /\ (word_below (bk_gl L j m) t /\ word_below (bk_size L j m t) q))) /\ bk_ins L D j m t q c)"
			'(!! relationAt a b @ exp @ !! exeqd j @ !! exeqd m @ !! exeqd t @ !! exeqd q @ aneqd
				(aneq1d (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl)))
				(Lsyl bkLc_k_bk_ins_6 (Lsyl (bi2i mSetEq) anr))))
		(theorem F bkL_rowC ((L D class) (j M T q j1 m1 t1 q1 i c set))
			#"j1 = j -> m1 = M -> t1 = T -> q1 = q -> ((i = bk_idx L j1 m1 t1 q1 /\ ((word_below (bk_nb L) j1 /\ word_below (ms (bk_n L j1)) m1) /\ (word_below (bk_gl L j1 m1) t1 /\ word_below (bk_size L j1 m1 t1) q1))) /\ bk_ins L D j1 m1 t1 q1 c <-> (i = bk_idx L j M T q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q))) /\ bk_ins L D j M T q c)"
			(let*
				((hj (bkA 4 1)) (hm (bkA 4 2)) (ht (bkA 4 3)) (hq (bkA 4 4))
					(s (lambda (h) (list 'Lsyl '(bi1i mSetEq) h))))
				(bkE 4
					`(aneqd
						(aneqd
							(Lsyl Teqeq2
								(mEqTrd (Lsyl bkLc_k_bk_idx_1 ,hj) (mEqTrd (Lsyl bkLc_k_bk_idx_2 ,hm) (mEqTrd (Lsyl bkLc_k_bk_idx_3 ,ht) (Lsyl bkLc_k_bk_idx_4 ,hq)))))
							(aneqd
								(aneqd (Lsyl xBelowIdx ,(s hj)) (bitrd (Lsyl xBelowBound (Lsyl Tsuceq (Lsyl bkLc_k_bk_n_1 ,hj))) (Lsyl xBelowIdx ,(s hm))))
								(aneqd (bitrd (Lsyl xBelowBound (mEqTrd (Lsyl bkLc_k_bk_gl_1 ,hj) (Lsyl bkLc_k_bk_gl_2 ,hm))) (Lsyl xBelowIdx ,(s ht))) (bitrd (Lsyl xBelowBound (mEqTrd (Lsyl bkLc_k_bk_size_1 ,hj) (mEqTrd (Lsyl bkLc_k_bk_size_2 ,hm) (Lsyl bkLc_k_bk_size_3 ,ht)))) (Lsyl xBelowIdx ,(s hq))))))
						(bitrd (Lsyl bkLc_k_bk_ins_2 ,hj)
							(bitrd (Lsyl bkLc_k_bk_ins_3 ,hm)
								(bitrd (Lsyl bkLc_k_bk_ins_4 ,ht) (Lsyl bkLc_k_bk_ins_5 ,hq))))))))
		(theorem F pub bk_EAt ((L D class) (j M T q set) (E class))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> word_below (bk_size L j M T) q -> bk_ins L D j M T q E -> x_at (bk_E L D) (bk_idx L j M T q) = E"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 6 k))))
					(let* ((R (list 'iand (list 'iand (h 2) (h 3)) (list 'iand (h 4) (h 5)))))
						(let*
							((K '(Lsyl anr (Lsyl anr (Lsyl anr anr))))
								(eq (lambda (p) (list 'Lsyl '(bi2i mSetEq) p))))
							(let*
								((BODY (list 'mpbird (bkS_nApp 'bkL_rowC (list (eq (list 'Lsyl 'anl (list 'Lsyl 'anr '(Lsyl anr anr)))) (eq '(Lsyl anl (Lsyl anr anr))) (eq '(Lsyl anl anr)) (eq 'anl))) (list 'Lsyl (list 'iand (list 'iand '(Lsyl anrr anl) (list 'Lsyl R '(Lsyl anl anl))) (list 'mpbird '(Lsyl bkLc_k_bk_ins_6 anr) (list 'Lsyl (h 6) '(Lsyl anl anl)))) K))))
								(let* ((INJ (bkS_nApp 'bkL_idxInj (list (list 'Lsyl R 'anll) '(Lsyl anr (Lsyl anl anr)) '(mEqTrd (opsSym (Lsyl anrr anl)) (Lsyl anl (Lsyl anl anr))))))) (let* ((FWD (list '!! 'opsElim 'j1 (list '!! 'opsElim 'm1 (list '!! 'opsElim 't1 (list '!! 'opsElim 'q1 (list 'exp (list 'sylc 'bkL_insFun (list 'Lsyl 'anr (list 'mpbid (bkS_nApp 'bkL_rowC (list (list 'opsSym (list 'Lsyl 'anll INJ)) (list 'opsSym (list 'Lsyl 'anlr INJ)) (list 'opsSym (list 'Lsyl 'anrl INJ)) (list 'opsSym (list 'Lsyl 'anrr INJ)))) 'anr)) (list 'Lsyl (h 6) 'anll))))))))) (with-dummies (aux1) (bkE 6 (list '!! 'opsUseNat 'i (list 'Lsyl 'anl (bkS_nApp 'bk_idxLt (list (h 1) (h 2) (h 3) (h 4) (h 5)))) (list 'mEqTrd '(Lsyl x_atCong (opsSym anrr)) (list 'sylc 'bkS_nxatSet (list 'Lsyl 'bkL_insSet (list 'anwl (h 6))) (list '!! 'iald 'c (list 'bitrd '(La1i (!! bkL_Eat j1 m1 t1 q1)) (list 'ibid FWD (list 'exp (list '!! 'put 'j1 (list 'exp (list '!! 'put 'm1 (list 'exp (list '!! 'put 't1 (list 'exp (list '!! 'put 'q1 (list 'exp BODY)))))))))))))))))))))))))
		# After a straight-line node comes the next spine node or the next then-arm node
		(theorem F bkL_opNotBr ((T class)) #"bk_isOp T \/ bk_isEff T -> ~ bk_isBr T"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				`(eori (!! eex f @ !! eex a @ !! eex k ,(bkL-n3 'sem_neOB))
					(!! eex f @ !! eex a @ !! eex k ,(bkL-n3 'sem_neEB)))))
		(theorem F bkL_notEndLt ((L D J class) (M set))
			#"bk_blockOk L D J -> word_below (ms (bk_n L J)) M -> (bk_isOp (bk_node L J M mz) \/ bk_isEff (bk_node L J M mz)) \/ bk_isBr (bk_node L J M mz) -> paLT M (bk_n L J)"
			(with-dummies (aux1)
				'(exp @ exp @ Lmpd
					(mpbid (sylc bkS_TltSucc (word_belowNat anlr) (La1i pTheNat)) (Lsyl anr anlr)) @ eord
					(exp anr)
					(exp @ sylc bkL_endNot (Lsyl bkL_endOkEnd (Lsyl bkL_blkEnd an3l))
						(mpbid
							(oreqd
								(oreqd (Lsyl bkS_nisOpCong @ Lsyl bkS_nCongM anr) (Lsyl bkL_isEffCong @ Lsyl bkS_nCongM anr))
								(Lsyl bkL_isBrCong @ Lsyl bkS_nCongM anr)) (Lsyl anr anl))))))
		(theorem F bkL_glNext ((L D J class) (M set))
			#"bk_blockOk L D J -> word_below (ms (bk_n L J)) M -> paLT M (bk_n L J) -> paLT mz (bk_gl L J (ms M))"
			'(exp @ exp @ !! opsUseNat m (Lsyl pSuccNat (word_belowNat (Lsyl anr anl))) @ mpbid
				(Lsyl ordLtCongR (Lsyl bkLc_k_bk_gl_2 anrr)) @ Lsyl anl @ sylc bkL_glEx an3l
				(iand anrl
					(mpbird (Lsyl word_ltCongL anrr)
						(sylc bkL_ltS (word_belowNat (Lsyl anlr anl)) (Lsyl anr anl))))))
		(theorem F bkL_nextS ((L J M T class))
			#"pNat M -> T = mz -> bk_gl L J M = u1 -> bk_idx L J M T (bk_size L J M T) = bk_idx L J (ms M) mz mz"
			(mm1-proof
				(let*
					((SZ
							'(mEqTrd (Lsyl bkLc_k_bk_ns_3 anr)
								(mEqTrd (La1i (ax_mp (Teqcom wrW_s0) bkLc_k_bk_ns_3)) (mEqTrd (La1i (bkS_sumSucc pZeroNat)) (mEqTrd (Taddeqd (La1i bkS_sumZero) (La1i (bkL_szAt pZeroNat))) (Dadd01 (La1i pTheNat))))))))
					(let*
						((EL
								'(mEqTrd (Taddeqd (mEqTrd (Lsyl bkLc_k_bk_ns_3 anlr) (La1i bkS_sumZero)) (Lsyl bkLc_k_bk_size_3 anlr)) (Dadd01 (La1i pTheNat))))
							(ER
								`(mEqTrd (Taddeq2d (mEqTrd (Dadd02 (La1i bkS_sumNat)) (La1i bkS_sumZero))) (mEqTrd (Dadd02 (La1i bkS_sumNat)) (mEqTrd (Lsyl bkS_sumSucc anll) (Taddeq2d (mEqTrd (Lsyl bkL_gszAt anll) ,SZ)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20) (bkE 3 `(Taddeq2d (mEqTrd (Taddeq2d ,EL) (opsSym ,ER)))))))))
		(theorem F bkL_nextT ((L J M T class))
			#"pNat T -> bk_idx L J M T (bk_size L J M T) = bk_idx L J M (ms T) mz"
			'(Taddeq2d @ Taddeq2d @ opsSym @ mEqTrd (Dadd02 (La1i bkS_sumNat)) @ mEqTrd (Lsyl bkS_sumSucc Lid)
				(Taddeq2d (Lsyl bkL_szAt Lid))))
		(theorem F pub bk_idxNext ((L D class) (j M T set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> (bk_isOp (bk_node L j M T) \/ bk_isEff (bk_node L j M T)) -> bk_idx L j M T (bk_size L j M T) = bk_idx L j (bk_fwM M T) (bk_fwT T) mz /\ ((pNat (bk_fwM M T) /\ paLT (bk_fwM M T) (ms (bk_n L j))) /\ (pNat (bk_fwT T) /\ paLT (bk_fwT T) (bk_gl L j (bk_fwM M T))))"
			(mm1-proof
				(let*
					((blk (list 'sylc 'bkL_srcBlk (bkA 5 1) (bkA 5 2))) (wM (bkA 5 3)) (wT (bkA 5 4))
						(K (bkA 5 5)) (nM (list 'word_belowNat (bkA 5 3)))
						(nT (list 'word_belowNat (bkA 5 4))))
					(let*
						((FW
								(lambda (fwm fwt) (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_idx_2 fwm) (list 'Lsyl 'bkLc_k_bk_idx_3 fwt)))))
							(B1
								(lambda (fwm lt) (list 'mpbird (list 'aneqd (list 'Lsyl 'bNatCong fwm) (list 'Lsyl 'word_ltCongL fwm)) lt)))
							(B2
								(lambda (fwm fwt lt) (list 'mpbird (list 'aneqd (list 'Lsyl 'bNatCong fwt) (list 'bitrd (list 'Lsyl 'word_ltCongL fwt) (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkLc_k_bk_gl_2 fwm)))) lt))))
						(let*
							((K0 (list 'mpbid (list 'oreqd (list 'Lsyl 'bkS_nisOpCong '(Lsyl bkLc_k_bk_node_3 anr)) (list 'Lsyl 'bkL_isEffCong '(Lsyl bkLc_k_bk_node_3 anr))) (bkL-lift K 1))))
							(let*
								((GL `(Lsyl bkL_glUniq (orld (iand (Lsyl bkL_opNotBr ,K0) (La1i mEqId))))) (MLT (list 'bkS_Tsyl3 'bkL_notEndLt (bkL-lift blk 1) (bkL-lift wM 1) (list 'Lsyl 'orl K0))) (TP (list 'sylc 'ordNonzero (bkL-lift nT 1) 'anr)) (GLG '(Lsyl bkL_glUniq (Lsyl anl anr))) (FWM `(Lsyl wr_iteF ,(bkL-lift 'anr 3))))
								(with-dummies (aux1 aux2 aux3) (bkE 5 `(casesd (exp (iand (mEqTrd (bkS_Tsyl3 bkL_nextS ,(bkL-lift nM 1) anr ,GL) ,(FW '(Lsyl wr_iteT anr) '(Lsyl wr_iteT anr))) (iand ,(B1 '(Lsyl wr_iteT anr) (list 'iand (list 'Lsyl 'pSuccNat (bkL-lift nM 1)) (list 'sylc 'bkL_ltS (bkL-lift nM 1) MLT))) ,(B2 '(Lsyl wr_iteT anr) '(Lsyl wr_iteT anr) (list 'iand '(La1i pZeroNat) (list 'bkS_Tsyl3 'bkL_glNext (bkL-lift blk 1) (bkL-lift wM 1) MLT)))))) (exp (casesd (exp (!! opsUse g (Lsyl (!! eex x (!! eex b (!! eex c anr))) (bkS_Tsyl3 bkL_grpBr ,(bkL-lift blk 2) ,(bkL-lift wM 2) anr)) (Lmpd (bkS_Tsyl3 bkL_brAt (Lsyl anr anr) (mpbid (Lsyl xBelowBound ,GLG) ,(bkL-lift wT 3)) ,(bkL-lift TP 2)) (eord (exp (sylc bkL_endNot (Lsyl bkL_endOkEnd (Lsyl anr anr)) (Lsyl orl ,(bkL-lift K 4)))) (exp (iand (mEqTrd (Lsyl bkL_nextT ,(bkL-lift nT 4)) ,(FW FWM FWM)) (iand ,(B1 FWM (list 'iand (bkL-lift nM 4) (list 'Lsyl 'anr (bkL-lift wM 4)))) ,(B2 FWM FWM (list 'iand (list 'Lsyl 'pSuccNat (bkL-lift nT 4)) (list 'mpbird (list 'Lsyl 'ordLtCongR (bkL-lift GLG 1)) '(Lsyl anl anr))))))))))) (exp (sylc absurd (Lsyl anr anl) (sylc bkL_lt1 ,(bkL-lift nT 2) (mpbid (Lsyl ordLtCongR (Lsyl bkL_glUniq (orld (iand anr (La1i mEqId))))) (Lsyl anr ,(bkL-lift wT 2)))))))))))))))))
		# Slot counts
		# Addresses: slots, then data cells below `2^31`
		(theorem F bkL_addLe ((A B class)) #"pNat A -> pNat B -> paLT A (pAdd A B) \/ A = pAdd A B"
			'(exp @ Lmpd (Lsyl bkS_TzeroLe anr) @ eord
				(exp @ orrd @ mEqTrd (opsSym (Dadd02 (Lsyl anl anl))) (Taddeq2d anr))
				(exp @ orld @ mpbid (Lsyl word_ltCongL (Dadd02 (Lsyl anl anl)))
					(bkS_Tsyl3 wrW_ltAddL (La1i pZeroNat) (Lsyl anl anl) anr))))
		(theorem F bkL_leLt ((A B C class)) #"pNat A -> paLT A B \/ A = B -> paLT B C -> paLT A C"
			'(exp @ exp @ Lmpd (Lsyl anr anl) @ eord
				(exp @ bkS_Tsyl3 ordTrans (Lsyl anll anl) anr (Lsyl anr anl))
				(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl))))
		(theorem F bkL_addrCong ((A B class)) #"A = B -> bk_addr A = bk_addr B"
			'(Taddeq2d (Tmuleq2d Lid)))
		(theorem F pub bk_addrLt ((L D K class))
			#"bk_ok L D -> pNat K -> paLT K (bk_total L) -> paLT (pAdd (bk_addr K) bk_ten) (bk_ca L mz) \/ pAdd (bk_addr K) bk_ten = bk_ca L mz"
			(mm1-proof
				(let*
					((nK (list 'Lsyl (bkA 3 2) 'anl)) (nd '(Lsyl indNatCv (Lsyl anl anr)))
						(eqd '(Lsyl anr anr)))
					(let* ((nmK (list 'Lsyl 'pSuccNat nK)))
						(let*
							((E1 (list 'Lsyl 'bk_addrSucc nK))
								(E2 (list 'mEqTrd (list 'sylc 'bk_addrPlus nmK nd) (list 'mEqTrd (list 'Lsyl 'bkL_addrCong eqd) '(opsSym (mEqTrd (Taddeq2d (Dmul02 (La1i tu8))) (Dadd02 (La1i bkL_caBase))))))))
							(refine
								(bkE 3 (list 'Lmpd (bkA 3 3) (list 'Lcom12 (list '!! 'eex 'd (list 'Lcom12 (list 'exp (list 'mpbird (list 'oreqd (list 'bitrd (list 'Lsyl 'word_ltCongL E1) (list 'Lsyl 'ordLtCongR (list 'opsSym E2))) (list 'Teqeqd E1 (list 'opsSym E2))) (list 'sylc 'bkL_addLe (list 'Lsyl 'bk_addrNat nmK) (list 'sylc 'pMulNat '(La1i bkL_tenNat) nd)))))))))))))))
		# Supported source whose one-past-end data address fits a disp32 operand
		(def F bk_layout ((L D class)) wff #"bk_src L D /\ paLT (bk_ca L (bk_ncells D)) u80000000")
		(theorem F bk_okLayout ((L D class)) #"bk_ok L D -> bk_layout L D"
			'(iand anl anrr))
		(theorem F pub bk_caLt ((L D C class))
			#"bk_layout L D -> pNat C -> paLT C (bk_ncells D) -> paLT (pAdd (bk_ca L C) u8) u80000000"
			(mm1-proof
				(let*
					((nC (list 'Lsyl (bkA 3 2) 'anl)) (src (list 'Lsyl 'anl (list 'Lsyl (bkA 3 1) 'anl)))
						(bnd (list 'Lsyl 'anr (list 'Lsyl (bkA 3 1) 'anl)))
						(nd '(Lsyl indNatCv (Lsyl anl anr))) (eqd '(Lsyl anr anr)))
					(let* ((nmC (list 'Lsyl 'pSuccNat nC)))
						(let*
							((E1 (list 'mEqTrd '(Taddeq2d (opsSym (mEqTrd (Tmuleq2d (La1i (Teqcom wrW_s0))) (Dmul12 (La1i tu8))))) (list 'mEqTrd (list 'bkS_Tsyl3 'bk_caPlus src nC '(La1i tu1)) (list 'Lsyl 'bkL_caCong (list 'bkS_nadd1 nC)))))
								(E2 (list 'mEqTrd (list 'bkS_Tsyl3 'bk_caPlus src nmC nd) (list 'Lsyl 'bkL_caCong eqd))))
							(refine
								(bkE 3 (list 'Lmpd (bkA 3 3) (list 'Lcom12 (list '!! 'eex 'd (list 'Lcom12 (list 'exp (list 'mpbird (list 'Lsyl 'word_ltCongL E1) (list 'bkS_Tsyl3 'bkL_leLt (list 'sylc 'bk_caNat src nmC) (list 'mpbid (list 'oreqd (list 'Lsyl 'ordLtCongR E2) (list 'Lsyl 'Teqeq2 E2)) (list 'sylc 'bkL_addLe (list 'sylc 'bk_caNat src nmC) (list 'sylc 'pMulNat '(La1i tu8) nd))) bnd))))))))))))))))
