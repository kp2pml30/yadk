# Transpiled once from R3.2.2/bk/run.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk stepOp) F) R3.2.2/bk/stepOp:)
		(prefix (only (R3.2.2 bk stepCtl) F) R3.2.2/bk/stepCtl:)
		(only (R0.2b library logic) foldl))
	(export F bkR-ap bkR-anl bkR-h bkR-up bkR-SS bkR-SJ bkR-SB)
	(begin
		(define F (unit "R3.2.2/bk/run"))
		(import-unit F R3.2.2/bk/stepOp:F)
		(import-unit F R3.2.2/bk/stepCtl:F)
		(define bkR-ap
			(mm1-fix-variadic
				(lambda (bkR-ap %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define (bkR-anl k) (if (= k 0) 'Lid (if (= k 1) 'anl (list 'Lsyl 'anl (bkR-anl (- k 1))))))
		(define (bkR-h n i)
			(let* ((d (- (- n 1) i))) (if (= i 0) (bkR-anl d) (if (= d 0) 'anr (list 'Lsyl 'anr (bkR-anl d))))))
		(define (bkR-up k e) (if (= k 0) e (list 'Lsyl e (bkR-anl k))))
		(theorem F bkR_use2
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ Lcom12 @ exp h))
		(theorem F bkR_addrCong ((A B class)) #"A = B -> bk_addr A = bk_addr B"
			'(Lsyl Taddeq2 Tmuleq2))
		(theorem F bkR_phCongK ((L class) (c0 r set) (A B class))
			#"A = B -> (bk_ph L c0 A r <-> bk_ph L c0 B r)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) '(!! exeqd j @ !! exeqd m @ !! exeqd q @ aneq1d @ aneq1d Teqeq1)))
		(theorem F bkR_nodeCong ((L J M N class)) #"M = N -> bk_node L J M = bk_node L J N"
			'(!! mAbsCond aux1 @ !! exeqd b @ !! exeqd m @ !! exeqd t @ aneq1d @ aneq2d Teqeq2))
		(theorem F bkR_tyCongM ((L J M M2 N T class)) #"M = M2 -> (bk_ty L J M N T <-> bk_ty L J M2 N T)"
			'(oreqd (aneqd ordLtCongR (!! exeqd i @ aneq1d Teqeq2))
				(aneqd (noteqd ordLtCongR) (!! exeqd i @ aneq1d @ Lsyl Teqeq1 Taddeq1))))
		(theorem F bkR_argCongM ((L J M M2 X T class)) #"M = M2 -> (bk_arg L J M X T <-> bk_arg L J M2 X T)"
			'(!! exeqd n @ aneq2d @ aneqd (Lsyl ordLtCongR Taddeq2) bkR_tyCongM))
		(theorem F bkR_argWordCongM ((L J M M2 X class))
			#"M = M2 -> (bk_argWord L J M X <-> bk_argWord L J M2 X)"
			'(!! exeqd t @ aneq2d bkR_argCongM))
		(theorem F bkR_dropCongd ((G wff) (L L2 J J2 class) (l set) (h1 #"G -> L = L2") (h2 #"G -> J = J2"))
			#"G -> (bk_drop L J l <-> bk_drop L2 J2 l)"
			'(!! exeqd z @ !! exeqd j @ aneq1d @ aneqd (Lsyl Teqeq2 h1) (Lsyl Teqeq2 h2)))
		(theorem F bkR_nthCongd ((G wff) (L L2 J X class) (h #"G -> L = L2"))
			#"G -> (bk_nth L J X <-> bk_nth L2 J X)"
			'(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d @ bkR_dropCongd h (La1i mEqId)))
		(theorem F bkR_lenCong ((L L2 class)) #"L = L2 -> bk_len L = bk_len L2"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ !! exeqd l @ aneq1d @ bkR_dropCongd Lid
				(La1i mEqId)))
		(theorem F bkR_listLend ((G wff) (A A2 class) (h #"G -> A = A2"))
			#"G -> (bk_list A (bk_len A) <-> bk_list A2 (bk_len A2))"
			'(aneqd (Lsyl bNatCong @ Lsyl bkR_lenCong h)
				(!! exeqd l @ aneq1d @ bkR_dropCongd h (Lsyl bkR_lenCong h))))
		(theorem F bkR_jmpOkCong ((L J M X A M2 X2 A2 class))
			#"M = M2 -> X = X2 -> A = A2 -> (bk_jmpOk L J M X A <-> bk_jmpOk L J M2 X2 A2)"
			(with-dummies (aux1)
				'(exp @ exp @ aneqd
					(aneqd
						(!! exeqd n @ !! exeqd i @ !! exeqd v @ !! exeqd s @ !! exeqd k @ aneq1d @ aneqd
							(Lsyl Teqeq1 anlr) (Lsyl Teqeq2 anll))
						(aneqd (bkR_listLend anr)
							(aneqd (Lsyl word_ltCongL @ Lsyl bkR_lenCong anr)
								(Lsyl word_ltCongL @ Taddeqd (Taddeq2d anll) (Lsyl bkR_lenCong anr)))))
					(!! aleqd t @ imeqd (aneq2d @ Lsyl ordLtCongR @ Lsyl bkR_lenCong anr)
						(!! exeqd y @ aneqd (bkR_nthCongd anr) (Lsyl bkR_argWordCongM anll))))))
		(theorem F bkR_srcAtCongT ((L class) (c0 set) (J T T2 class) (g s set))
			#"T = T2 -> (bk_srcAt L c0 J T g s <-> bk_srcAt L c0 J T2 g s)"
			(with-dummies (aux1)
				'(!! exeqd v @ !! exeqd e @ !! exeqd c @ !! exeqd S @ !! exeqd b @ !! exeqd s0 @ !! exeqd w @
					aneq2d @ aneq2d @ aneq2d @ aneq1d @ !! exeqd z @ !! exeqd n @ !! exeqd t @ aneq2d @ aneq1d
					Teqeq2)))
		(theorem F bkR_phJmpCongT ((L class) (c0 set) (J M T T2 O Q class) (r set))
			#"T = T2 -> (bk_phJmp L c0 J M T O Q r <-> bk_phJmp L c0 J M T2 O Q r)"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(!! exeqd x @ !! exeqd a @ !! exeqd g @ !! exeqd s @ aneq1d @ aneqd Teqeq1 @ aneq1d
					bkR_srcAtCongT)))
		# Shapes of terminators
		(define bkR-SS '(ir_pairIsSet ir_setIsSet ir_setIsSet))
		(define bkR-SJ (list 'ir_pairIsSet 'ir_n3IsSet bkR-SS))
		(define bkR-SB (list 'ir_pairIsSet 'ir_setIsSet (list 'ir_pairIsSet bkR-SJ bkR-SJ)))
		(theorem F bkR_eqNe ((F wff) (A B T class) (h #"~ A = B")) #"T = A -> T = B -> F"
			'(exp @ Lsyl (ax_mp h absurd) @ sylc Teqtr3 anl anr))
		(theorem F bkR_notOpJ ((T class) (x a set)) #"T = ir_jmp x a -> ~ bk_isOp T"
			'(Lcon2 @ !! eex f @ !! eex b @ !! eex k @ Lsyl inot @ bkR_eqNe sem_neOJ))
		(theorem F bkR_neOB ((f a k x x1 a1 x2 a2 set))
			#"~ ir_op f a k = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)"
			(list 'sem_hdNe 'ir_czIsSet (list 'ir_pairIsSet 'ir_setIsSet bkR-SS) 'ir_n2IsSet bkR-SB 'sem_n02))
		(theorem F bkR_notOpB ((T class) (x x1 a1 x2 a2 set))
			#"T = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> ~ bk_isOp T"
			'(Lcon2 @ !! eex f @ !! eex b @ !! eex k @ Lsyl inot @ bkR_eqNe bkR_neOB))
		(theorem F bkR_neBX ((x x1 a1 x2 a2 y set)) #"~ ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) = ir_exit y"
			(list 'sem_hdNe 'ir_n2IsSet bkR-SB 'ir_n4IsSet 'ir_setIsSet 'sem_n24))
		(theorem F bkR_neBJ ((x x1 a1 x2 a2 y b set)) #"~ ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) = ir_jmp y b"
			(list 'sem_hdNe 'ir_n2IsSet bkR-SB 'ir_n3IsSet bkR-SS 'sem_n23))
		(theorem F bkR_jmpInj ((x a y b set)) #"ir_jmp x a = ir_jmp y b -> x = y /\ a = b"
			(list 'Lsyl '(ir_pairInjC ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet)
				(list 'Lsyl 'anr (list 'ir_pairInjC 'ir_n3IsSet bkR-SS 'ir_n3IsSet bkR-SS))))
		(theorem F bkR_brInj ((x x1 a1 x2 a2 y b c set))
			#"ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) = ir_br y b c -> ir_jmp x1 a1 = b /\ ir_jmp x2 a2 = c"
			(list 'Lsyl (list 'ir_pairInjC bkR-SJ bkR-SJ 'ir_setIsSet 'ir_setIsSet)
				(list 'Lsyl 'anr
					(list 'Lsyl
						(list 'ir_pairInjC 'ir_setIsSet (list 'ir_pairIsSet bkR-SJ bkR-SJ) 'ir_setIsSet bkR-SS)
						(list 'Lsyl 'anr
							(list 'ir_pairInjC 'ir_n2IsSet bkR-SB 'ir_n2IsSet
								(list 'ir_pairIsSet 'ir_setIsSet bkR-SS)))))))
		(theorem F bkR_phJmpShape ((L class) (c0 set) (J M T O Q class) (r set) (bound x a set))
			#"bk_phJmp L c0 J M T O Q r -> E. x E. a T = ir_jmp x a"
			(with-dummies (aux1 aux2 aux3 aux4) '(!! eximi x @ !! eximi a @ !! eex g @ !! eex s anll)))
		# A node that is no operation is the terminator
		(theorem F bkR_nIsM ((bound j m set) (L class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> ~ bk_isOp (bk_node L j m) -> m = bk_n L j"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
				(let*
					((blk '(Lmpd anllr (Lsyl (!! eal j) (Lsyl anrl an3l)))) (ch '(Lsyl anl anr))
						(nEq '(Lsyl bk_nUniq (Lsyl anl anr))) (pn0 '(Lsyl anl (Lsyl anl anr)))
						(mb '(Lsyl anlr anl)) (pm '(Lsyl bNatCv (Lsyl anl (Lsyl anlr anl)))))
					`(exp
						(exp
							(exp
								(!! opsUse n0 (Lsyl anrl ,blk) (Lmpd (sylc ordSuccBound ,pm (mpbid (Lsyl ordLtCongR (Lsyl Tsuceq ,nEq)) (Lsyl anr ,mb))) (eord (exp (mEqTrd (mpbid (sylc pPeano2 (Lsyl ,pm anl) (Lsyl ,pn0 anl)) anr) (Lsyl Teqcom (Lsyl ,nEq anl)))) (exp (Lmpd (Lmpd (iand (Lsyl anl (Lsyl ,mb anl)) (mpbid (sylc ordSucc (Lsyl ,pm anl) (Lsyl ,pn0 anl)) anr)) (Lsyl (!! eal m) (Lsyl anrr (Lsyl ,ch anl)))) (Lsyl absurd (Lsyl anr (Lsyl anl anl))))))))))))))
		(def F local bkR_jt ((L J M class) (dummy a x set)) wff
			#"E. x E. a (bk_node L J M = ir_jmp x a /\ bk_jmpOk L J M x a)")
		(theorem F bkR_jmpTerm ((bound j m x a set) (L class))
			#"E. x E. a bk_node L j m = ir_jmp x a -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> m = bk_n L j /\ bkR_jt L j m"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(let*
					((mEq '(Lmpd (Lsyl bkR_notOpJ an3l) (Lmpd anr (Lmpd anlr (Lsyl bkR_nIsM anllr)))))
						(nNM (lambda (k) (bkR-up k `(Lsyl bkR_nodeCong ,mEq)))) (nJ '(Lsyl an3l anl)))
					`(!! eex x
						(!! eex a
							(exp
								(exp (exp (iand ,mEq (Lmpd (Lsyl anr (Lsyl anrr (Lmpd anlr (Lsyl (!! eal j) (Lsyl anrl anllr))))) (eord (eord (Lcom12 (!! eex y (Lcom12 (exp (sylc (bkR_eqNe sem_neJX) ,nJ (mEqTrd ,(nNM 1) (Lsyl anl anr))))))) (Lcom12 (!! eex y (!! eex a3 (Lcom12 (exp (Lsyl (!! iex y) (Lsyl (!! iex a3) (iand (mEqTrd ,(nNM 1) (Lsyl anl anr)) (mpbid ,(bkR-ap 'bkR_jmpOkCong (bkR-up 1 (list 'Lsyl 'Teqcom mEq)) '(La1i mEqId) '(La1i mEqId)) (Lsyl anr anr))))))))))) (Lcom12 (!! eex y (!! eex b (!! eex c (Lcom12 (exp (sylc (bkR_eqNe sem_neBJ) (mEqTrd ,(nNM 1) (Lsyl anl anr)) ,nJ))))))))))))))))))
		(theorem F bkR_brCore ((bound a3 a4 x3 x4 set) (L J M class) (x1 a1 x2 a2 b c set))
			#"E. x3 E. a3 E. x4 E. a4 ((b = ir_jmp x3 a3 /\ c = ir_jmp x4 a4) /\ (bk_jmpOk L J (bk_n L J) x3 a3 /\ bk_jmpOk L J (bk_n L J) x4 a4)) -> ir_jmp x1 a1 = b -> ir_jmp x2 a2 = c -> bk_n L J = M -> bk_jmpOk L J M x1 a1 /\ bk_jmpOk L J M x2 a2"
			(let*
				((ji1 '(Lsyl bkR_jmpInj (mEqTrd anllr (Lsyl anll an3l))))
					(ji2 '(Lsyl bkR_jmpInj (mEqTrd anlr (Lsyl anlr an3l)))))
				`(!! eex x3
					(!! eex a3
						(!! eex x4
							(!! eex a4 (exp (exp (exp (iand (mpbid ,(bkR-ap 'bkR_jmpOkCong 'anr (list 'Lsyl 'Teqcom (list 'Lsyl 'anl ji1)) (list 'Lsyl 'Teqcom (list 'Lsyl 'anr ji1))) (Lsyl anrl an3l)) (mpbid ,(bkR-ap 'bkR_jmpOkCong 'anr (list 'Lsyl 'Teqcom (list 'Lsyl 'anl ji2)) (list 'Lsyl 'Teqcom (list 'Lsyl 'anr ji2))) (Lsyl anrr an3l))))))))))))
		(theorem F bkR_brTerm ((bound j m set) (L class) (x x1 a1 x2 a2 set))
			#"bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> m = bk_n L j /\ (bk_jmpOk L j m x1 a1 /\ bk_jmpOk L j m x2 a2)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(let*
					((mEq '(Lmpd (Lsyl bkR_notOpB an3l) (Lmpd anr (Lmpd anlr (Lsyl bkR_nIsM anllr)))))
						(nN `(mEqTrd (Lsyl bkR_nodeCong (Lsyl ,mEq anl)) (Lsyl anl anr)))
						(nB '(Lsyl an3l anl)))
					`(exp
						(exp
							(exp
								(iand ,mEq (Lmpd (Lsyl anr (Lsyl anrr (Lmpd anlr (Lsyl (!! eal j) (Lsyl anrl anllr))))) (eord (eord (Lcom12 (!! eex y (Lcom12 (exp (sylc (bkR_eqNe bkR_neBX) ,nB ,nN))))) (Lcom12 (!! eex y (!! eex a3 (Lcom12 (exp (sylc (bkR_eqNe bkR_neBJ) ,nB ,nN))))))) (Lcom12 (!! eex y (!! eex b (!! eex c (Lcom12 (exp ,(bkR-ap 'bkR_brCore '(Lsyl anrr anr) (list 'Lsyl 'anl (list 'Lsyl 'bkR_brInj (list 'mEqTrd (list 'Lsyl 'Teqcom nB) nN))) (list 'Lsyl 'anr (list 'Lsyl 'bkR_brInj (list 'mEqTrd (list 'Lsyl 'Teqcom nB) nN))) (list 'Lsyl 'Teqcom (list 'Lsyl mEq 'anl))))))))))))))))))
		# Slot counts
		(theorem F bkR_u2Nat () #"pNat u2"
			'(gd0 (gd1 pZeroNat)))
		(theorem F bkR_jszNat ((A class)) #"pNat (bk_len A) -> pNat (bk_jsz A)"
			'(Lsyl (Lcom12 pAddNat bkR_u2Nat) (Limidm pAddNat)))
		(theorem F bkR_lt02 () #"paLT mz u2"
			'(gLt (gd1 pZeroNat) (Taddeq1 (Tsuceq (Teqcom (Tadd0 pZeroNat))))))
		(theorem F bkR_jszPos ((A class)) #"pNat (bk_len A) -> paLT mz (bk_jsz A)"
			'(mpbid (Lsyl ordLtCongR (Daddcom (La1i bkR_u2Nat) (Limidm pAddNat)))
				(bytes_catBoundA (Limidm pAddNat) (La1i pZeroNat) (La1i bkR_lt02))))
		(theorem F bkR_arm1Lt ((A B class))
			#"pNat (bk_len A) -> pNat (bk_len B) -> paLT (pAdd u2 (bk_jsz A)) (pAdd u2 (pAdd (bk_jsz A) (bk_jsz B)))"
			'(exp @ bytes_shiftLt (La1i bkR_u2Nat) (Lsyl bkR_jszNat anl)
				(mpbid (Lsyl word_ltCongL @ Lsyl pAdd0 @ Lsyl bkR_jszNat anl)
					(bytes_shiftLt (Lsyl bkR_jszNat anl) (La1i pZeroNat) (Lsyl bkR_jszPos anr)))))
		(theorem F bkR_arm2Eq ((A B class))
			#"pNat (bk_len A) -> pNat (bk_len B) -> pAdd (pAdd u2 (bk_jsz A)) (bk_jsz B) = pAdd u2 (pAdd (bk_jsz A) (bk_jsz B))"
			'(exp @ Daddass (La1i bkR_u2Nat) (Lsyl bkR_jszNat anl) (Lsyl bkR_jszNat anr)))
		(theorem F bkR_jmpLenNat ((L J M X A class)) #"bk_jmpOk L J M X A -> pNat (bk_len A)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) '(Lsyl anl @ Lsyl anl anlr)))
		# Building phases; the slot index is first named by a fresh set so that the phase witnesses may occur in it
		(theorem F bkR_phI ((bound k j m q x x1 a1 x2 a2 set) (L class) (c0 r set))
			#"(k = bk_idx L j m q /\ (word_below (bk_nb L) j /\ (word_below (ms (bk_n L j)) m /\ word_below (bk_size L j m) q))) -> ((bk_phOp L c0 j m q r \/ bk_phExit L c0 j m q r) \/ (bk_phJmp L c0 j m (bk_node L j m) mz q r \/ (bk_phBr L c0 j m q r \/ E. x E. x1 E. a1 E. x2 E. a2 (bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ (bk_phJmp L c0 j m (ir_jmp x1 a1) u2 q r \/ bk_phJmp L c0 j m (ir_jmp x2 a2) (pAdd u2 (bk_jsz a1)) q r))))) -> bk_ph L c0 k r"
			'(exp @ Lsyl (!! iex j) @ Lsyl (!! iex m) @ Lsyl (!! iex q) @ iand anl anr))
		(theorem F bkR_phAt ((bound j m q x x1 a1 x2 a2 set) (L class) (c0 r set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> ((bk_phOp L c0 j m q r \/ bk_phExit L c0 j m q r) \/ (bk_phJmp L c0 j m (bk_node L j m) mz q r \/ (bk_phBr L c0 j m q r \/ E. x E. x1 E. a1 E. x2 E. a2 (bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ (bk_phJmp L c0 j m (ir_jmp x1 a1) u2 q r \/ bk_phJmp L c0 j m (ir_jmp x2 a2) (pAdd u2 (bk_jsz a1)) q r))))) -> bk_ph L c0 (bk_idx L j m q) r"
			'(exp @ exp @ exp @ exp @ !! opsUse k
				(Lsyl (!! eximi k anr) @ Lsyl anl @ Lmpd anlr @ Lmpd anllr @ Lmpd an3lr @ Lsyl bk_idxLt
					an4l) @ mpbid (Lsyl bkR_phCongK anr) @ Lmpd (Lsyl anr anl) @ Lsyl bkR_phI @ iand anr @
				iand (Lsyl an3lr anl) @ iand (Lsyl anllr anl) (Lsyl anlr anl)))
		# Phase cases
		(theorem F bkR_caseJ0 ((bound j m q set) (L class) (c0 w tr p r t set))
			#"bk_ok L -> bk_init L c0 w -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> bk_phJmp L c0 j m (bk_node L j m) mz q r -> x_state (bk_image L) p r -> p = bk_addr (bk_idx L j m q) -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
				(let*
					((h (lambda (i) (bkR-h 9 i))) (src (list 'Lsyl 'anl (h 0)))
						(jt (bkR-ap 'bkR_jmpTerm (list 'Lsyl 'bkR_phJmpShape (h 5)) src (h 2) (h 3)))
						(u (lambda (k e) (bkR-up k e))) (nE '(Lsyl anl anr)) (okJ '(Lsyl anr anr))
						(lenN '(Lsyl bkR_jmpLenNat (Lsyl anr anr))))
					`(exp
						(exp
							(exp
								(exp (exp (exp (exp (exp (!! bkR_use2 x3 a3 (Lsyl anr ,jt) ,(bkR-ap 'bk_stepJmp (u 1 (h 0)) (u 1 (h 1)) (u 1 (h 2)) (u 1 (h 3)) (u 1 (h 4)) '(La1i pZeroNat) (list 'Lsyl 'orr (list 'mEqTrd (list 'Dadd01 (list 'Lsyl 'bkR_jszNat lenN)) (list 'Lsyl 'Teqcom (list 'Lsyl 'bk_sizeJmp nE)))) (list '!! 'iald 'e (list 'exp (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'Lsyl '(!! iex x3) (list 'Lsyl '(!! iex a3) (list 'iand (u 1 nE) 'anr))))))) okJ (list 'Lsyl 'bkK_notOpJ nE) (list '!! 'iald 'r2 (list '!! 'iald 'q2 (list 'exp (list 'exp (bkR-ap 'bkR_phAt (u 3 src) (u 3 (h 2)) (u 3 (h 3)) 'anlr (list 'Lsyl 'orr (list 'Lsyl 'orl (list 'mpbird (list 'Lsyl 'bkR_phJmpCongT (u 2 nE)) 'anr)))))))) (list 'mpbid (list 'Lsyl 'bkR_phJmpCongT nE) (u 1 (h 5))) (u 1 (h 6)) (u 1 (h 7)) (u 1 (h 8)))))))))))))))
		(theorem F bkR_caseArms ((bound j m q x x1 a1 x2 a2 set) (L class) (c0 w tr p r t set))
			#"E. x E. x1 E. a1 E. x2 E. a2 (bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ (bk_phJmp L c0 j m (ir_jmp x1 a1) u2 q r \/ bk_phJmp L c0 j m (ir_jmp x2 a2) (pAdd u2 (bk_jsz a1)) q r)) -> bk_ok L -> bk_init L c0 w -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> word_below (bk_size L j m) q -> x_state (bk_image L) p r -> p = bk_addr (bk_idx L j m q) -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
				(let*
					((h (lambda (i) (bkR-h 9 i))) (u (lambda (k e) (bkR-up k e))) (nE (list 'Lsyl 'anl (h 0)))
						(src (list 'Lsyl 'anl (h 1))) (bt (bkR-ap 'bkR_brTerm nE src (h 3) (h 4)))
						(ok1 (list 'Lsyl 'anrl bt)) (ok2 (list 'Lsyl 'anrr bt))
						(n1 (list 'Lsyl 'bkR_jmpLenNat ok1)) (n2 (list 'Lsyl 'bkR_jmpLenNat ok2))
						(sz (list 'Lsyl 'bk_sizeBr nE))
						(wit
							(lambda (e)
								(list 'Lsyl '(!! iex x) (list 'Lsyl '(!! iex x1) (list 'Lsyl '(!! iex a1) (list 'Lsyl '(!! iex x2) (list 'Lsyl '(!! iex a2) e)))))))
						(arm
							(lambda (O sel nO bound okA)
								(list 'exp (bkR-ap 'bk_stepJmp (u 1 (h 1)) (u 1 (h 2)) (u 1 (h 3)) (u 1 (h 4)) (u 1 (h 5)) nO bound (list '!! 'iald 'e (list 'exp (list 'Lsyl 'orr (wit (list 'iand (u 2 nE) (if O (list 'Lsyl 'orl (list 'Lsyl 'orr 'anr)) '(Lsyl orr anr))))))) (u 1 okA) (u 1 (list 'Lsyl 'bkF_notOpB nE)) (list '!! 'iald 'r2 (list '!! 'iald 'q2 (list 'exp (list 'exp (bkR-ap 'bkR_phAt (u 3 src) (u 3 (h 3)) (u 3 (h 4)) 'anlr (list 'Lsyl 'orr (list 'Lsyl 'orr (list 'Lsyl 'orr (wit (list 'iand (u 3 nE) (list 'Lsyl sel 'anr))))))))))) 'anr (u 1 (h 6)) (u 1 (h 7)) (u 1 (h 8)))))))
					`(!! eex x
						(!! eex x1
							(!! eex a1
								(!! eex x2 (!! eex a2 (exp (exp (exp (exp (exp (exp (exp (exp (Lmpd (Lsyl anr ,(h 0)) (eord ,(arm #true 'orl '(La1i bkR_u2Nat) (list 'Lsyl 'orl (list 'mpbird (list 'Lsyl 'ordLtCongR (u 1 sz)) (bkR-ap 'bkR_arm1Lt (u 1 n1) (u 1 n2)))) ok1) ,(arm #false 'orr (list 'Lsyl '(pAddNat bkR_u2Nat) (list 'Lsyl 'bkR_jszNat (u 1 n1))) (list 'Lsyl 'orr (list 'mEqTrd (bkR-ap 'bkR_arm2Eq (u 1 n1) (u 1 n2)) (list 'Lsyl 'Teqcom (u 1 sz)))) ok2)))))))))))))))))))
		(theorem F bkR_slot ((bound k set) (L class) (c0 w tr p r t set))
			#"bk_ph L c0 k r -> bk_ok L -> bk_init L c0 w -> x_state (bk_image L) p r -> a64_cfg p r tr t -> p = bk_addr k -> bk_next L c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(let*
					((h (lambda (i) (bkR-h 6 i))) (b (list 'Lsyl 'anl (h 0))) (jb (list 'Lsyl 'anrl b))
						(mb (list 'Lsyl 'anl (list 'Lsyl 'anrr b)))
						(qb (list 'Lsyl 'anr (list 'Lsyl 'anrr b)))
						(pI (list 'mEqTrd (h 5) (list 'Lsyl 'bkR_addrCong (list 'Lsyl 'anl b))))
						(st
							(lambda (f)
								(list 'exp (bkR-ap f (bkR-up 1 (h 1)) (bkR-up 1 (h 2)) (bkR-up 1 jb) (bkR-up 1 mb) (bkR-up 1 qb) 'anr (bkR-up 1 (h 3)) (bkR-up 1 pI) (bkR-up 1 (h 4)))))))
					`(!! eex j
						(!! eex m
							(!! eex q
								(exp (exp (exp (exp (exp (Lmpd (Lsyl anr ,(h 0)) (eord (eord ,(st 'bk_stepOp) ,(st 'bk_stepExit)) (eord ,(st 'bkR_caseJ0) (eord ,(st 'bk_stepBr) (exp ,(bkR-ap 'bkR_caseArms 'anr (bkR-up 1 (h 1)) (bkR-up 1 (h 2)) (bkR-up 1 jb) (bkR-up 1 mb) (bkR-up 1 qb) (bkR-up 1 (h 3)) (bkR-up 1 pI) (bkR-up 1 (h 4)))))))))))))))))))
		(theorem F bkR_case2 ((bound k set) (L class) (c0 w tr p r t set))
			#"E. k (p = bk_addr k /\ bk_ph L c0 k r) -> bk_ok L -> bk_init L c0 w -> x_state (bk_image L) p r -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(let* ((h (lambda (i) (bkR-h 5 i))))
				`(!! eex k
					(exp
						(exp
							(exp (exp ,(bkR-ap 'bkR_slot (list 'Lsyl 'anr (h 0)) (h 1) (h 2) (h 3) (h 4) (list 'Lsyl 'anl (h 0))))))))))
		(theorem F bkR_case3 ((bound k j i set) (L class) (c0 w tr p r t set))
			#"E. k E. j ((pNat k /\ paLT k (bk_total L)) /\ ((pNat j /\ paLT j bk_ten) /\ (p = pAdd (bk_addr k) j /\ (bytes_seq (x_at (bk_E L) k) bk_ten /\ (A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (bk_E L) k) i = bk_nopB) /\ bk_ph L c0 (ms k) r))))) -> bk_ok L -> bk_init L c0 w -> x_state (bk_image L) p r -> a64_cfg p r tr t -> bk_next L c0 tr t"
			(let*
				((h (lambda (i) (bkR-h 5 i))) (b (h 0)) (rr (list 'Lsyl 'anr b)) (y (list 'Lsyl 'anr rr)))
				`(!! eex k
					(!! eex j
						(exp
							(exp (exp (exp ,(bkR-ap 'bk_stepPad (h 1) (h 2) (list 'Lsyl 'anll b) (list 'Lsyl 'anlr b) (list 'Lsyl 'anll rr) (list 'Lsyl 'anlr rr) (list 'Lsyl 'anl y) (list 'Lsyl 'anrl y) (list 'Lsyl 'anl (list 'Lsyl 'anrr y)) (list 'Lsyl 'anr (list 'Lsyl 'anrr y)) (h 3) (h 4))))))))))
		(theorem F bk_invNext ((L class) (c0 w tr t set))
			#"bk_ok L -> bk_init L c0 w -> bk_inv L c0 tr t -> bk_next L c0 tr t"
			(with-dummies (aux1 aux2 aux3)
				(let*
					((ok '(Lsyl anll anl)) (it '(Lsyl anlr anl)) (cf '(Lsyl anl (Lsyl anr anl)))
						(st '(Lsyl anrl (Lsyl anr anl))))
					`(exp
						(Lcom12
							(!! eex p
								(!! eex r (Lcom12 (exp (Lmpd (Lsyl anrr anr) (eord (eord (exp ,(bkR-ap 'bk_stepEntry ok it 'anr st cf)) (exp ,(bkR-ap 'bkR_case2 'anr ok it st cf))) (exp ,(bkR-ap 'bkR_case3 'anr ok it st cf)))))))))))))
		(theorem F bkR_atCongM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			'(!! iald k @ bitr3g (bicom (!! xAtBit i b)) (bicom (!! xAtBit i b))
				(!! exeqd i @ !! exeqd b @ aneq1d @ aneq2d wrW_atCongM)))
		(theorem F bkR_wordCong ((A B class)) #"A = B -> (x_word A <-> x_word B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F bkR_stateCong ((M P R P2 R2 class))
			#"P = P2 -> R = R2 -> (x_state M P R <-> x_state M P2 R2)"
			'(exp @ aneqd (aneq2d @ Lsyl bkR_wordCong anl)
				(!! aleqd j @ imeq2d @ Lsyl bkR_wordCong @ Lsyl bkR_atCongM anr)))
		(theorem F bkR_cfgPR ((p r p2 r2 tr t set))
			#"p =s p2 -> r =s r2 -> (a64_cfg p r tr t <-> a64_cfg p2 r2 tr t)"
			'(exp @ !! exeqd x @ aneqd (Lsyl fOpL anr) (Lsyl fOpL anl)))
		(theorem F bk_invInit ((L class) (c0 tr p r t set))
			#"bk_ok L -> x_start (bk_image L) p -> x_state (bk_image L) p r -> a64_cfg p r tr t -> bk_inv L c0 tr t"
			(with-dummies (aux1 aux2 aux3)
				'(La1i @ exp @ exp @ !! put p2 @ exp @ !! put r2 @ exp @ iand
					(mpbid (sylc bkR_cfgPR (Lsyl eqcom anrl) (Lsyl eqcom anl)) (Lsyl anr anrr)) @ iand
					(mpbid
						(sylc bkR_stateCong (Lsyl (bi2i mSetEq) @ Lsyl eqcom anrl)
							(Lsyl (bi2i mSetEq) @ Lsyl eqcom anl)) (Lsyl anlr anrr)) @ Lsyl orl @ Lsyl orl @
					sylc Teqtr (Lsyl (bi2i mSetEq) anrl) (Lsyl x_startEntry @ Lsyl anll anrr))))
		(theorem F bkR_cfgCong ((p r tr a b set)) #"a =s b -> (a64_cfg p r tr a <-> a64_cfg p r tr b)"
			'(!! exeqd x @ aneq2d pairEqOut))
		(theorem F bkR_invCong ((L class) (c0 tr a b set))
			#"a =s b -> (bk_inv L c0 tr a <-> bk_inv L c0 tr b)"
			(with-dummies (aux1 aux2 aux3) '(!! exeqd p @ !! exeqd r @ aneq1d bkR_cfgCong)))
		(theorem F bk_invReach ((L class) (c0 w tr p r n t set))
			#"bk_ok L -> bk_init L c0 w -> x_start (bk_image L) p -> x_state (bk_image L) p r -> a64_reach (bk_image L) p r tr n t -> bk_inv L c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(exp @ exp @ exp @ exp @ !! opsUse c anr @ Lsyl (bi1i @ !! relationAt a b (La1i bkR_invCong))
					@ Lmpd (Lsyl anr anr) @ Lsyl foldInduction @ iand
					(!! iald e1 @ a1d @ Lsyl (bi2i @ !! relationAt a b (La1i bkR_invCong)) @ Lmpd
						(Lsyl anl anr) @ Lmpd (Lsyl anr @ Lsyl anl anl) @ Lmpd
						(Lsyl anr @ Lsyl anl @ Lsyl anl anl) @ Lsyl bk_invInit @ Lsyl anl @ Lsyl anl @ Lsyl
						anl @ Lsyl anl anl)
					(!! iald n1 @ !! iald m1 @ !! iald v1 @ !! iald w1 @ exp @ a1d @ exp @ Lsyl
						(bi2i @ !! relationAt a b (La1i bkR_invCong)) @ Lmpd anr @ Lsyl (!! eal w1) @ Lsyl
						anll @ Lmpd (Lsyl (bi1i @ !! relationAt a b (La1i bkR_invCong)) anlr) @ Lmpd
						(Lsyl anr @ Lsyl anl @ Lsyl anl @ Lsyl anl @ Lsyl anl anll) @ Lsyl bk_invNext @ Lsyl
						anl @ Lsyl anl @ Lsyl anl @ Lsyl anl @ Lsyl anl anll))))
		(theorem F bk_invCfg ((L class) (c0 tr t p r u set)) #"bk_inv L c0 tr t -> a64_cfg p r u t -> u = tr"
			(with-dummies (aux1 aux2 aux3) '(!! eex p2 @ !! eex r2 @ exp @ Lsyl anrr @ sylc a64_cfgInj anr anll)))
		(theorem F bkR_fstEl ((z set) (X class) (bound x a b set))
			#"z ec. bk_fst X <-> E. x E. a E. b ((x = X /\ zOp a b x) /\ z es. a)"
			'(!! mBeta y @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq))
		# `bk_fst X` is a set: the first component when `X` is a pair, empty otherwise
		(theorem F bkR_fstSet ((X class)) #"ir_isSet (bk_fst X)"
			'(cases
				(!! eex x @ !! eex a @ !! eex b @ Lsyl (!! iex a) @ !! iald z @ ibid
					(exp @ Lsyl (bi2i bkR_fstEl) @ Lsyl (!! iex x) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand
						anl (Lsyl (bi1i mMember) anr))
					(syl5 (bi1i bkR_fstEl) @ Lcom12 @ !! eex x2 @ !! eex a2 @ !! eex b2 @ Lcom12 @ exp @ Lsyl
						(bi2i mMember) @ sylc ax_9
						(Lsyl anl @ sylc opInject
							(mpbid (Lsyl pairEqOut @ Lsyl (bi1i mSetEq) @ sylc Teqtr4 (Lsyl anll anr) anll)
								(Lsyl anlr anr)) anlr) (Lsyl anr anr)))
				(!! opsUse e (La1i emptySet) @ Lsyl (!! iex e) @ !! iald z @ ibid
					(exp @ Lmpd (Lsyl (bi1i mMember) anr) @ Lsyl absurd @ Lsyl (!! eal z) anlr)
					(syl5 (bi1i bkR_fstEl) @ exp @ Lmpd (Lsyl (!! eximi x @ !! eximi a @ !! eximi b anl) anr)
						@ Lsyl absurd anll))))
		(theorem F bk_initExists ((bound c set) (L class) (w set)) #"E. c bk_init L c w"
			'(ax_mp bkR_fstSet @ !! eex v @ !! opsUse n (La1i emptySet) @ !! opsUse e
				(La1i @ !! orderedPairExists e) @ Lmpd (La1i @ !! orderedPairExists c) @ !! eximd c @ exp
				@ Lsyl (!! iex v) @ Lsyl (!! iex e) @ Lsyl (!! iex n) @ iand (iand anr anlr)
				(iand (Lsyl anr anll) (Lsyl anl anll))))))
