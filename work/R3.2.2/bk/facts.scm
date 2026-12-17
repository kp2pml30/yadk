# Transpiled once from R3.2.2/bk/facts.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk facts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk flow) F) R3.2.2/bk/flow:)
		(only (R0.2b library logic) foldl))
	(export F bkF-ap bkF-anl bkF-up bkF-SS bkF-SJ bkF-SB bkF-J bkF-M bkF-P)
	(begin
		(define F (unit "R3.2.2/bk/facts"))
		(import-unit F R3.2.2/bk/flow:F)
		(define bkF-ap
			(mm1-fix-variadic
				(lambda (bkF-ap %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define (bkF-anl k) (if (= k 0) 'Lid (if (= k 1) 'anl (list 'Lsyl 'anl (bkF-anl (- k 1))))))
		(define (bkF-up k e) (if (= k 0) e (list 'Lsyl e (bkF-anl k))))
		# Congruences in the block, node and argument positions (after P0's `fwC_*`)
		(theorem F bkF_cAt ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_at L J = bk_at L K"
			'(!! mAbsCond aux1 @ !! exeqd j @ !! exeqd x @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F bkF_cFst ((G wff) (X Y class) (h #"G -> X = Y")) #"G -> bk_fst X = bk_fst Y"
			'(!! mAbsCond aux1 @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F bkF_cSnd ((G wff) (X Y class) (h #"G -> X = Y")) #"G -> bk_snd X = bk_snd Y"
			'(!! mAbsCond aux1 @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F bkF_cSig ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_sig L J = bk_sig L K"
			'(bkF_cFst (bkF_cSnd (bkF_cAt h))))
		(theorem F bkF_cBody ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_body L J = bk_body L K"
			'(bkF_cSnd (bkF_cSnd (bkF_cAt h))))
		(theorem F bkF_cDropL ((G wff) (L M J class) (l set) (h #"G -> L = M"))
			#"G -> (bk_drop L J l <-> bk_drop M J l)"
			'(!! exeqd z @ !! exeqd j @ aneq1d @ aneq1d @ Lsyl Teqeq2 h))
		(theorem F bkF_cDropJ ((G wff) (L J K class) (l set) (h #"G -> J = K"))
			#"G -> (bk_drop L J l <-> bk_drop L K l)"
			'(!! exeqd z @ !! exeqd j @ aneq1d @ aneq2d @ Lsyl Teqeq2 h))
		(theorem F bkF_cNth
			((G wff) (L M J K X Y class) (hl #"G -> L = M") (hj #"G -> J = K") (hx #"G -> X = Y"))
			#"G -> (bk_nth L J X <-> bk_nth M K Y)"
			'(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneqd
				(bitrd (bkF_cDropL hl) (bkF_cDropJ hj)) (Lsyl Teqeq2 hx)))
		(theorem F bkF_cLen ((G wff) (L M class) (h #"G -> L = M")) #"G -> bk_len L = bk_len M"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ !! exeqd l @ aneq1d @ bkF_cDropL h))
		(theorem F bkF_cK ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_k L J = bk_k L K"
			'(bkF_cLen (bkF_cSig h)))
		(theorem F bkF_cNode ((G wff) (L J K M N class) (hj #"G -> J = K") (hm #"G -> M = N"))
			#"G -> bk_node L J M = bk_node L K N"
			'(!! mAbsCond aux1 @ !! exeqd b @ !! exeqd m @ !! exeqd t @ aneq1d @ aneqd
				(Lsyl Teqeq2 (bkF_cBody hj)) (Lsyl Teqeq2 hm)))
		(theorem F bkF_cIsOp ((G wff) (T U class) (h #"G -> T = U")) #"G -> (bk_isOp T <-> bk_isOp U)"
			'(!! exeqd f @ !! exeqd a @ !! exeqd k @ Lsyl Teqeq1 h))
		(theorem F bkF_cN ((G wff) (L J K class) (h #"G -> J = K")) #"G -> bk_n L J = bk_n L K"
			'(Lsyl wrCode_theCong @ !! mAbsCond aux1 @ aneq2d @ aneq2d @ aneqd
				(noteqd @ bkF_cIsOp @ bkF_cNode h (La1i mEqId))
				(!! aleqd i @ imeq2d @ bkF_cIsOp @ bkF_cNode h (La1i mEqId))))
		(theorem F bkF_cResTy ((G wff) (X Y T class) (h #"G -> X = Y"))
			#"G -> (bk_resTy X T <-> bk_resTy Y T)"
			(with-dummies (aux1 aux2 aux3) '(!! exeqd f @ !! exeqd a @ !! exeqd k @ aneq1d @ Lsyl Teqeq1 h)))
		(theorem F bkF_cTy ((G wff) (L J K M N I T class) (hj #"G -> J = K") (hm #"G -> M = N"))
			#"G -> (bk_ty L J M I T <-> bk_ty L K N I T)"
			'(oreqd
				(aneqd (Lsyl ordLtCongR hm)
					(!! exeqd i @ aneqd (Lsyl Teqeq2 hm) (bkF_cResTy (bkF_cNode hj (La1i mEqId)))))
				(aneqd (noteqd (Lsyl ordLtCongR hm))
					(!! exeqd i @ aneqd (Lsyl Teqeq1 (Lsyl Taddeq1 hm))
						(bkF_cNth (bkF_cSig hj) (La1i mEqId) (La1i mEqId))))))
		(theorem F bkF_cArg
			((G wff) (L J K M N X Y T class) (hj #"G -> J = K") (hm #"G -> M = N") (hx #"G -> X = Y"))
			#"G -> (bk_arg L J M X T <-> bk_arg L K N Y T)"
			'(!! exeqd n @ aneqd (Lsyl Teqeq1 hx) @ aneqd (Lsyl ordLtCongR @ Taddeqd (bkF_cK hj) hm)
				(bkF_cTy hj hm)))
		(theorem F bkF_cArgW ((G wff) (L J K M N X class) (hj #"G -> J = K") (hm #"G -> M = N"))
			#"G -> (bk_argWord L J M X <-> bk_argWord L K N X)"
			'(!! exeqd t @ aneq2d @ bkF_cArg hj hm (La1i mEqId)))
		(theorem F bkF_cList ((G wff) (A B class) (h #"G -> A = B"))
			#"G -> (bk_list A (bk_len A) <-> bk_list B (bk_len B))"
			'(aneqd (Lsyl bNatCong @ bkF_cLen h)
				(!! exeqd l @ aneq1d @ bitrd (bkF_cDropL h) (bkF_cDropJ @ bkF_cLen h))))
		(theorem F bkF_cJmpOk
			((G wff) (L J K M N X Y A B class) (hj #"G -> J = K") (hm #"G -> M = N") (hx #"G -> X = Y")
				(ha #"G -> A = B"))
			#"G -> (bk_jmpOk L J M X A <-> bk_jmpOk L K N Y B)"
			(with-dummies (aux1)
				'(aneqd
					(aneqd
						(!! exeqd n @ !! exeqd i @ !! exeqd v @ !! exeqd s @ !! exeqd k @ aneqd
							(aneqd (Lsyl Teqeq1 hx) (Lsyl Teqeq2 hm))
							(aneq1d @ Lsyl Teqeq1 @ bkF_cNode hj (La1i mEqId)))
						(aneqd (bkF_cList ha)
							(aneqd (Lsyl word_ltCongL @ bkF_cLen ha)
								(Lsyl word_ltCongL @ Taddeqd (Taddeqd (bkF_cK hj) hm) (bkF_cLen ha)))))
					(!! aleqd t @ imeqd (aneq2d @ Lsyl ordLtCongR @ bkF_cLen ha)
						(!! exeqd y @ aneqd (bkF_cNth ha (La1i mEqId) (La1i mEqId)) (bkF_cArgW hj hm))))))
		(theorem F bkF_cWb ((G wff) (M N class) (a b set) (hm #"G -> M = N") (h #"G -> a =s b"))
			#"G -> (word_below M a <-> word_below N b)"
			'(aneqd (Lsyl bFin h) (bitrd (Lsyl word_ltCongL @ Lsyl (bi2i mSetEq) h) (Lsyl ordLtCongR hm))))
		# Node shapes
		(define bkF-SS '(ir_pairIsSet ir_setIsSet ir_setIsSet))
		(define bkF-SJ (list 'ir_pairIsSet 'ir_n3IsSet bkF-SS))
		(define bkF-SB (list 'ir_pairIsSet 'ir_setIsSet (list 'ir_pairIsSet bkF-SJ bkF-SJ)))
		(theorem F bkF_eqNe ((F wff) (A B T class) (h #"~ A = B")) #"T = A -> T = B -> F"
			'(exp @ Lsyl (ax_mp h absurd) @ sylc Teqtr3 anl anr))
		(theorem F bkF_notOpX ((T class) (x set)) #"T = ir_exit x -> ~ bk_isOp T"
			'(Lcon2 @ !! eex f @ !! eex b @ !! eex k @ Lsyl inot @ bkF_eqNe sem_neOX))
		(theorem F bkF_neOB ((f a k x x1 a1 x2 a2 set))
			#"~ ir_op f a k = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2)"
			(list 'sem_hdNe 'ir_czIsSet (list 'ir_pairIsSet 'ir_setIsSet bkF-SS) 'ir_n2IsSet bkF-SB 'sem_n02))
		(theorem F bkF_notOpB ((T class) (x x1 a1 x2 a2 set))
			#"T = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> ~ bk_isOp T"
			'(Lcon2 @ !! eex f @ !! eex b @ !! eex k @ Lsyl inot @ bkF_eqNe bkF_neOB))
		(theorem F bkF_neBX ((x x1 a1 x2 a2 y set)) #"~ ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) = ir_exit y"
			(list 'sem_hdNe 'ir_n2IsSet bkF-SB 'ir_n4IsSet 'ir_setIsSet 'sem_n24))
		(theorem F bkF_neBJ ((x x1 a1 x2 a2 y b set)) #"~ ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) = ir_jmp y b"
			(list 'sem_hdNe 'ir_n2IsSet bkF-SB 'ir_n3IsSet bkF-SS 'sem_n23))
		(theorem F bkF_exitInj ((x y set)) #"ir_exit x = ir_exit y -> x = y"
			'(Lsyl anr (ir_pairInjC ir_n4IsSet ir_setIsSet ir_n4IsSet ir_setIsSet)))
		(theorem F bkF_jmpInj ((x a y b set)) #"ir_jmp x a = ir_jmp y b -> x = y /\ a = b"
			(list 'Lsyl '(ir_pairInjC ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet)
				(list 'Lsyl 'anr (list 'ir_pairInjC 'ir_n3IsSet bkF-SS 'ir_n3IsSet bkF-SS))))
		(theorem F bkF_brInj ((x x1 a1 x2 a2 y b c set))
			#"ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) = ir_br y b c -> x = y /\ (ir_jmp x1 a1 = b /\ ir_jmp x2 a2 = c)"
			(list 'Lsyl
				(list 'iand 'anl (list 'Lsyl (list 'ir_pairInjC bkF-SJ bkF-SJ 'ir_setIsSet 'ir_setIsSet) 'anr))
				(list 'Lsyl
					(list 'ir_pairInjC 'ir_setIsSet (list 'ir_pairIsSet bkF-SJ bkF-SJ) 'ir_setIsSet bkF-SS)
					(list 'Lsyl 'anr
						(list 'ir_pairInjC 'ir_n2IsSet bkF-SB 'ir_n2IsSet
							(list 'ir_pairIsSet 'ir_setIsSet bkF-SS))))))
		# A node that is no operation is the terminator
		(theorem F bkF_nIsM ((bound j m set) (L class))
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
		# The terminator facts with bound block and node
		(theorem F bkF_exitB ((bound j m set) (L class) (x set))
			#"bk_node L j m = ir_exit x -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> bk_arg L j m x (ir_tWord ir_w1)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(let*
					((mEq '(Lmpd (Lsyl bkF_notOpX an3l) (Lmpd anr (Lmpd anlr (Lsyl bkF_nIsM anllr)))))
						(nN `(mEqTrd (bkF_cNode (La1i mEqId) (Lsyl ,mEq anl)) (Lsyl anl anr)))
						(nX '(Lsyl an3l anl)))
					`(exp
						(exp
							(exp
								(Lmpd (Lsyl anr (Lsyl anrr (Lmpd anlr (Lsyl (!! eal j) (Lsyl anrl anllr))))) (eord (eord (Lcom12 (!! eex y (Lcom12 (exp (mpbid (bkF_cArg (La1i mEqId) (Lsyl Teqcom (Lsyl ,mEq anl)) (Lsyl Teqcom (Lsyl bkF_exitInj (sylc Teqtr3 ,nX ,nN)))) (Lsyl anr anr)))))) (Lcom12 (!! eex y (!! eex a3 (Lcom12 (exp (sylc (bkF_eqNe sem_neJX) ,nN ,nX))))))) (Lcom12 (!! eex y (!! eex b (!! eex c (Lcom12 (exp (sylc (bkF_eqNe sem_neBX) ,nN ,nX)))))))))))))))
		(theorem F bkF_brCore ((bound a3 a4 x3 x4 set) (L J M class) (x1 a1 x2 a2 b c set))
			#"E. x3 E. a3 E. x4 E. a4 ((b = ir_jmp x3 a3 /\ c = ir_jmp x4 a4) /\ (bk_jmpOk L J (bk_n L J) x3 a3 /\ bk_jmpOk L J (bk_n L J) x4 a4)) -> ir_jmp x1 a1 = b -> ir_jmp x2 a2 = c -> bk_n L J = M -> bk_jmpOk L J M x1 a1 /\ bk_jmpOk L J M x2 a2"
			(let*
				((ji1 '(Lsyl bkF_jmpInj (mEqTrd anllr (Lsyl anll an3l))))
					(ji2 '(Lsyl bkF_jmpInj (mEqTrd anlr (Lsyl anlr an3l)))))
				`(!! eex x3
					(!! eex a3
						(!! eex x4
							(!! eex a4 (exp (exp (exp (iand (mpbid (bkF_cJmpOk (La1i mEqId) anr (Lsyl Teqcom (Lsyl anl ,ji1)) (Lsyl Teqcom (Lsyl anr ,ji1))) (Lsyl anrl an3l)) (mpbid (bkF_cJmpOk (La1i mEqId) anr (Lsyl Teqcom (Lsyl anl ,ji2)) (Lsyl Teqcom (Lsyl anr ,ji2))) (Lsyl anrr an3l))))))))))))
		(theorem F bkF_brB ((bound j m set) (L class) (x x1 a1 x2 a2 set))
			#"bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> bk_arg L j m x (ir_tWord ir_w1) /\ (bk_jmpOk L j m x1 a1 /\ bk_jmpOk L j m x2 a2)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(let*
					((mEq '(Lmpd (Lsyl bkF_notOpB an3l) (Lmpd anr (Lmpd anlr (Lsyl bkF_nIsM anllr)))))
						(nN `(mEqTrd (bkF_cNode (La1i mEqId) (Lsyl ,mEq anl)) (Lsyl anl anr)))
						(nB '(Lsyl an3l anl)) (inj `(Lsyl bkF_brInj (mEqTrd (Lsyl Teqcom ,nB) ,nN)))
						(nm `(Lsyl Teqcom (Lsyl ,mEq anl))))
					`(exp
						(exp
							(exp
								(Lmpd (Lsyl anr (Lsyl anrr (Lmpd anlr (Lsyl (!! eal j) (Lsyl anrl anllr))))) (eord (eord (Lcom12 (!! eex y (Lcom12 (exp (sylc (bkF_eqNe bkF_neBX) ,nB ,nN))))) (Lcom12 (!! eex y (!! eex a3 (Lcom12 (exp (sylc (bkF_eqNe bkF_neBJ) ,nB ,nN))))))) (Lcom12 (!! eex y (!! eex b (!! eex c (Lcom12 (exp (iand (mpbid (bkF_cArg (La1i mEqId) ,nm (Lsyl Teqcom (Lsyl anl ,inj))) (Lsyl anrl anr)) ,(bkF-ap 'bkF_brCore '(Lsyl anrr anr) (list 'Lsyl 'anl (list 'Lsyl 'anr inj)) (list 'Lsyl 'anr (list 'Lsyl 'anr inj)) nm))))))))))))))))
		(theorem F bkF_fitB ((bound j m set) (L class))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1)))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27)
				(let*
					((blk '(Lmpd anlr (Lsyl (!! eal j) (Lsyl anrl anll))))
						(nEq '(Lsyl bk_nUniq (Lsyl anl anr))) (pn0 '(Lsyl anl (Lsyl anl anr)))
						(mb '(Lsyl anr anl)) (pm '(Lsyl bNatCv (Lsyl anl (Lsyl anr anl))))
						(pK `(Lsyl anl (Lsyl anl (Lsyl anlr (Lsyl ,blk anl))))) (lt0 '(Lsyl anr anr)))
					`(exp
						(exp
							(!! opsUse n0 (Lsyl anrl ,blk)
								(Lmpd (sylc ordSuccBound ,pm (mpbid (Lsyl ordLtCongR (Lsyl Tsuceq ,nEq)) (Lsyl anr ,mb))) (eord (exp (mpbird (Lsyl word_ltCongL (Lsyl Taddeq2 (mpbid (sylc pPeano2 (Lsyl ,pm anl) (Lsyl ,pn0 anl)) anr))) (Lsyl ,lt0 anl))) (exp (Lmpd (Lsyl ,lt0 anl) (Lmpd (bytes_shiftLt (Lsyl ,pK anl) (Lsyl ,pm anl) (mpbid (sylc ordSucc (Lsyl ,pm anl) (Lsyl ,pn0 anl)) anr)) (Lsyl ordTrans (sylc pAddNat (Lsyl ,pK anl) (Lsyl ,pm anl))))))))))))))
		# Regular block and node: rename to fresh bound sets
		(define bkF-J '(Lsyl (bi2i mSetEq) (Lsyl anr anl)))
		(define bkF-M '(Lsyl (bi2i mSetEq) anr))
		# The acceptance facts of the terminator at node `m`
		(theorem F bk_exitArg ((L class) (j m x set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> bk_node L j m = ir_exit x -> bk_arg L j m x (ir_tWord ir_w1)"
			(let* ((up (lambda (e) (list 'Lsyl e '(Lsyl anl anl)))))
				`(exp
					(exp
						(exp
							(!! opsUse j2 (La1i (!! ax_6 j2)) (!! opsUse m2 (La1i (!! ax_6 m2)) (mpbid (bkF_cArg ,bkF-J ,bkF-M (La1i mEqId)) ,(bkF-ap 'bkF_exitB (list 'mpbird (list 'Lsyl 'Teqeq1 (list 'bkF_cNode bkF-J bkF-M)) (up 'anr)) (up 'an3l) (list 'mpbird (list 'bkF_cWb '(La1i mEqId) '(Lsyl anr anl)) (up 'anllr)) (list 'mpbird (list 'bkF_cWb (list 'Lsyl 'Tsuceq (list 'bkF_cN bkF-J)) 'anr) (up 'anlr)))))))))))
		(theorem F bk_brArgs ((L class) (j m x x1 a1 x2 a2 set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> bk_arg L j m x (ir_tWord ir_w1) /\ (bk_jmpOk L j m x1 a1 /\ bk_jmpOk L j m x2 a2)"
			(let* ((up (lambda (e) (list 'Lsyl e '(Lsyl anl anl)))))
				`(exp
					(exp
						(exp
							(!! opsUse j2 (La1i (!! ax_6 j2)) (!! opsUse m2 (La1i (!! ax_6 m2)) (mpbid (aneqd (bkF_cArg ,bkF-J ,bkF-M (La1i mEqId)) (aneqd (bkF_cJmpOk ,bkF-J ,bkF-M (La1i mEqId) (La1i mEqId)) (bkF_cJmpOk ,bkF-J ,bkF-M (La1i mEqId) (La1i mEqId)))) ,(bkF-ap 'bkF_brB (list 'mpbird (list 'Lsyl 'Teqeq1 (list 'bkF_cNode bkF-J bkF-M)) (up 'anr)) (up 'an3l) (list 'mpbird (list 'bkF_cWb '(La1i mEqId) '(Lsyl anr anl)) (up 'anllr)) (list 'mpbird (list 'bkF_cWb (list 'Lsyl 'Tsuceq (list 'bkF_cN bkF-J)) 'anr) (up 'anlr)))))))))))
		# Slots of every node up to the terminator stay below 11
		(theorem F bk_fitAt ((L class) (j m set))
			#"bk_src L -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) m -> paLT (pAdd (bk_k L j) m) (Tb0 (Tb0 (Tb1 u1)))"
			(let* ((up (lambda (e) (list 'Lsyl e '(Lsyl anl anl)))))
				`(exp
					(exp
						(!! opsUse j2 (La1i (!! ax_6 j2))
							(!! opsUse m2 (La1i (!! ax_6 m2)) (mpbid (Lsyl word_ltCongL (Taddeqd (bkF_cK ,bkF-J) ,bkF-M)) ,(bkF-ap 'bkF_fitB (up 'anll) (list 'mpbird (list 'bkF_cWb '(La1i mEqId) '(Lsyl anr anl)) (up 'anlr)) (list 'mpbird (list 'bkF_cWb (list 'Lsyl 'Tsuceq (list 'bkF_cN bkF-J)) 'anr) (up 'anr))))))))))
		# Below a natural (P0's `fw_ltFin`)
		(define bkF-P
			(mm1-fix-variadic
				(lambda (bkF-P %args)
					(let* ((path (list-tail %args 0)))
						(foldl path 'Lid (lambda (acc d) (list 'Lsyl (if (equal? d 'l) 'anl 'anr) acc)))))))
		(def F local bkF_memP ((dummy b x set)) class #"{b | finiteNat b /\ A. x (x es. b -> finiteNat x)}")
		(theorem F bkF_memAt ((t set) (bound x set))
			#"t ec. bkF_memP <-> finiteNat t /\ A. x (x es. t -> finiteNat x)"
			'(!! mBeta b @ aneqd bFin @ !! aleqd x @ imeq1d memREq))
		(theorem F bkF_memInd () #"zIndC bkF_memP"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i bkF_memAt) @ iand finiteZero
					(!! iald x @ Lsyl absurd (!! eal x)))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i bkF_memAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i (!! bkF_memAt aux1)) anl)) anr)
					(!! iald x @ exp @ Lmpd (mpbid (Lsyl (!! eal x) (Lsyl anr anl)) anr) @ eord
						(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i bkF_memAt) (Lsyl anl anl))))
						(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i (!! bkF_memAt aux2)) (Lsyl anl anll))))))))
		(theorem F bkF_memFin ((bound b x set)) #"finiteNat b -> x es. b -> finiteNat x"
			'(Lsyl (!! eal x) (Lsyl anr (Lsyl (bi1i bkF_memAt) (finiteInduction bkF_memInd)))))
		(def F local bkF_addP ((a set) (dummy d set)) class #"{d | finiteNat d /\ a ec. pAdd (ms a) d}")
		(theorem F bkF_addAt ((a t set)) #"t ec. bkF_addP a <-> finiteNat t /\ a ec. pAdd (ms a) t"
			'(!! mBeta d @ aneqd bFin @ Lsyl tagElt @ Lsyl Taddeq2 @ bi2i mSetEq))
		(theorem F bkF_inSucc ((a set) (Y class)) #"a ec. Y -> a ec. ms Y"
			'(Lsyl (bi2i @ !! mBeta x @ oreqd clCong bEqSet1) orl))
		(theorem F bkF_addInd ((a set)) #"zIndC (bkF_addP a)"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i bkF_addAt) @ iand finiteZero @ !! opsUse b
					(La1i (!! successorExists b)) @ mpbird
					(Lsyl tagElt @ mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anl))
						(!! opsUse c (La1i (!! ax_6 c)) @ opsAddBase (Lsyl mSuccBridge anlr) anll
							(mpbird (Lsyl plusZero anll) anr))) (La1i @ mpbir mSuccBit @ orr eqid))
				(!! ax_gen d @ !! ax_gen e @ exp @ Lsyl (bi2i bkF_addAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i bkF_addAt) anl)) anr) @ !! opsUse b
					(La1i (! successorExists a b)) @ !! opsUse y (La1i (! ax_6 y d)) @ !! opsUsePlus y u
					(mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i bkF_addAt) (Lsyl anl anll)))) @ !!
					opsUse v (La1i (! successorExists u v)) @ mpbird
					(Lsyl tagElt @ mEqTrd (Lsyl Taddeq2 (Lsyl mSuccBridge (Lsyl anr an4l)))
						(opsAddStep (Lsyl mSuccBridge an3lr) (Lsyl (bi2i mSetEq) anllr)
							(mpbird (Lsyl bFin anllr) (Lsyl anl (Lsyl (bi1i bkF_addAt) (Lsyl anl an4l))))
							(mpbird (Lsyl succEqL anllr) (Lsyl anr an4l)) anlr anr))
					(Lsyl bkF_inSucc (Lsyl anr (Lsyl (bi1i bkF_addAt) (Lsyl anl an4l)))))))
		(theorem F bkF_ltFin ((B class) (bound a set)) #"paLT a B -> pNat B -> finiteNat a"
			`(!! eex d @ exp @ !! opsUse n anr @ sylc bkF_memFin ,(bkF-P 'r 'l) @ Lsyl (bi1i mMember) @
				mpbid (Lsyl tagElt @ mEqTrd ,(bkF-P 'l 'l 'r) (opsSym ,(bkF-P 'r 'r))) @ Lsyl anr @ Lsyl
				(bi1i bkF_addAt) @ Lsyl (finiteInduction bkF_addInd) ,(bkF-P 'l 'l 'l)))
		(theorem F bk_ltNat ((B class) (a set)) #"pNat B -> paLT a B -> pNat a"
			'(exp @ !! opsUse a2 (La1i @ !! ax_6 a2) @ Lsyl bNatCv @ mpbid (Lsyl bFin anr) @ sylc
				bkF_ltFin (mpbird (Lsyl word_ltCongL @ Lsyl (bi2i mSetEq) anr) (Lsyl anr anl))
				(Lsyl anl anl)))
		(theorem F bkF_use3
			((bound x y z set) (G Q wff) (P (wff x y z)) (n #"G -> E. x E. y E. z P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ Lcom12 @ exp h))
		# Pair components (as R3.2.2 `sxa_fst` / `sxa_snd`)
		(theorem F bkF_fst ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_fst (ir_pair A B) = A"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux4 @ !! eex aux2 @ mpbid
					(Lsyl eal @ Lsyl anl @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anll anr) (Lsyl anl anl)))))
		(theorem F bkF_snd ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_snd (ir_pair A B) = B"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux2 @ !! eex aux4 @ mpbid
					(Lsyl eal @ Lsyl anr @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anlr anr) (Lsyl anl anl)))))
		(theorem F bkF_blockParts ((L J class) (v s b set))
			#"bk_at L J = ir_block v s b -> bk_bv L J = v /\ (bk_sig L J = s /\ bk_body L J = b)"
			(let*
				((ss '(ir_pairIsSet ir_setIsSet ir_setIsSet))
					(sa (list 'mEqTrd '(bkF_cSnd Lid) (list 'La1i (list 'bkF_snd 'ir_setIsSet ss)))))
				(list 'iand (list 'mEqTrd '(bkF_cFst Lid) (list 'La1i (list 'bkF_fst 'ir_setIsSet ss)))
					(list 'iand (list 'mEqTrd (list 'bkF_cFst sa) '(La1i (bkF_fst ir_setIsSet ir_setIsSet)))
						(list 'mEqTrd (list 'bkF_cSnd sa) '(La1i (bkF_snd ir_setIsSet ir_setIsSet)))))))
		(theorem F bkF_progEl ((L class) (x set) (bound i set))
			#"x ec. bk_prog L <-> E. i (word_below (bk_nb L) i /\ bk_nth L i x)"
			'(!! mBeta y @ !! exeqd i @ aneq2d @ bkF_cNth (La1i mEqId) (La1i mEqId)
				(Lsyl (bi2i mSetEq) Lid)))
		(theorem F bkF_blockInB ((bound j S2 b2 set) (L class))
			#"bk_src L -> word_below (bk_nb L) j -> ir_block (bk_bv L j) (bk_sig L j) (bk_body L j) e. bk_prog L /\ A. S2 A. b2 (ir_block (bk_bv L j) S2 b2 e. bk_prog L -> S2 = bk_sig L j /\ b2 = bk_body L j)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(let*
					((src (lambda (k) (bkF-up k 'anl))) (jb (lambda (k) (bkF-up k 'anr)))
						(blk
							(lambda (k)
								(list 'Lmpd (jb k) (list 'Lsyl '(!! eal j) (list 'Lsyl 'anrl (src k))))))
						(pj (lambda (k) (bkF-up k '(Lsyl bkF_blockParts anr)))))
					`(exp
						(!! bkF_use3 v s b (Lsyl anll ,(blk 0))
							(!! opsUse y
								,(bkF-ap 'bk_listNth (list 'Lsyl 'anll (src 1)) (list 'Lsyl 'bNatCv (list 'Lsyl 'anl (jb 1))) (list 'Lsyl 'anr (jb 1)))
								(iand (Lsyl (!! iex y) (iand (mEqTrd (Lsyl Teqcom (Lsyl bk_nthAt anr)) (mEqTrd (Lsyl anr anl) (sylc ir_pairEq (Lsyl Teqcom (Lsyl anl ,(pj 1))) (sylc ir_pairEq (Lsyl Teqcom (Lsyl anrl ,(pj 1))) (Lsyl Teqcom (Lsyl anrr ,(pj 1))))))) (Lsyl (bi2i bkF_progEl) (Lsyl (!! iex j) (iand ,(jb 2) anr))))) (!! iald S2 (!! iald b2 (exp (!! opsUse x anr (!! opsUse i (Lsyl (bi1i bkF_progEl) (Lsyl anr anr)) (!! bkF_use3 v2 s2 b3 (Lsyl anll (Lmpd (Lsyl anl anr) (Lsyl (!! eal i) (Lsyl anrl ,(src 5))))) ,(let* ((pi '(Lsyl bkF_blockParts anr)) (xb2 '(mEqTrd (Lsyl Teqcom (Lsyl bk_nthAt (Lsyl anr (Lsyl anr anl)))) anr)) (xb1 (list 'mEqTrd '(Lsyl anl (Lsyl anr anll)) (list 'sylc 'ir_pairEq (list 'Lsyl 'anl (bkF-up 5 '(Lsyl bkF_blockParts anr))) '(La1i mEqId)))) (inj (list 'Lsyl '(ir_pairInjC ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet) ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)) (list 'sylc 'Teqtr3 xb1 xb2))) (inj2 (list 'Lsyl '(ir_pairInjC ir_setIsSet ir_setIsSet ir_setIsSet ir_setIsSet) (list 'Lsyl 'anr inj))) (ij (list 'Lmpd (list 'mEqTrd (list 'Lsyl 'anl pi) (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl 'anl inj)) (list 'Lsyl 'Teqcom (list 'Lsyl 'anl (bkF-up 5 '(Lsyl bkF_blockParts anr)))))) (list 'Lmpd (jb 6) (list 'Lmpd '(Lsyl anl (Lsyl anr anl)) (list 'Lsyl '(!! eal j) (list 'Lsyl '(!! eal i) (list 'Lsyl 'anll (list 'Lsyl 'anrr (src 6)))))))))) (list 'iand (list 'mEqTrd (list 'Lsyl 'anl inj2) (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl 'anrl pi)) (list 'bkF_cSig ij))) (list 'mEqTrd (list 'Lsyl 'anr inj2) (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl 'anrr pi)) (list 'bkF_cBody ij))))))))))))))))))
		(theorem F bkF_cBlockIn ((bound S2 b2 set) (G wff) (L J K class) (h #"G -> J = K"))
			#"G -> ((ir_block (bk_bv L J) (bk_sig L J) (bk_body L J) e. bk_prog L /\ A. S2 A. b2 (ir_block (bk_bv L J) S2 b2 e. bk_prog L -> S2 = bk_sig L J /\ b2 = bk_body L J)) <-> (ir_block (bk_bv L K) (bk_sig L K) (bk_body L K) e. bk_prog L /\ A. S2 A. b2 (ir_block (bk_bv L K) S2 b2 e. bk_prog L -> S2 = bk_sig L K /\ b2 = bk_body L K)))"
			(let* ((bv '(bkF_cFst (bkF_cAt h))))
				`(aneqd
					(!! exeqd x
						(aneq1d
							(Lsyl Teqeq2 (sylc ir_pairEq ,bv (sylc ir_pairEq (bkF_cSig h) (bkF_cBody h))))))
					(!! aleqd S2
						(!! aleqd b2
							(imeqd (!! exeqd x (aneq1d (Lsyl Teqeq2 (sylc ir_pairEq ,bv (La1i mEqId))))) (aneqd (Lsyl Teqeq2 (bkF_cSig h)) (Lsyl Teqeq2 (bkF_cBody h)))))))))
		# Block `j` is in the program, and the only block at its code value
		(theorem F bk_blockIn ((L class) (j set) (bound S2 b2 set))
			#"bk_src L -> word_below (bk_nb L) j -> ir_block (bk_bv L j) (bk_sig L j) (bk_body L j) e. bk_prog L /\ A. S2 A. b2 (ir_block (bk_bv L j) S2 b2 e. bk_prog L -> S2 = bk_sig L j /\ b2 = bk_body L j)"
			'(exp @ !! opsUse j2 (La1i @ !! ax_6 j2) @ mpbid (bkF_cBlockIn @ Lsyl (bi2i mSetEq) anr) @
				Lmpd (mpbird (bkF_cWb (La1i mEqId) anr) (Lsyl anr anl)) @ Lsyl bkF_blockInB @ Lsyl anl anl))))
