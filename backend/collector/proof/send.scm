# 1 word is copied, with a new copy of its object if there is none
(define-library (backend collector proof send)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof room) F) backend/collector/proof/room:)
		(prefix (only (backend collector proof facts) inv) facts-)
		(prefix (only (backend collector proof cells) F eight) backend/collector/proof/cells:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/send"))
		(import-unit F backend/collector/proof/room:F)
		(import-unit F backend/collector/proof/cells:F)
		(define str string-append)
		(define inv facts-inv)

		# --What a word of the store before is
		(theorem F cgs_lowPos ((L I C class)) #"cgc_low L I C -> paLT mz C" (named 'anl))
		(theorem F cgs_lowCode1 ((L I C class) (bound k w set)) #"cgc_low L I C -> pr k w e. L -> paLT w C" (named `(Lsyl ,(inst '(k w)) anrl)))
		(theorem F cgs_lowCode ((L I C class) (s b w set)) #"cgc_low L I C -> pr (pr s b) w e. L -> paLT w C"
			(of-names `((k ,(pS V V)) (z ,V)) '(imp (cgc_low L I C) (imp (wcel (pr k z) L) (paLT z C))) '(!! cgs_lowCode1 k z)))
		(theorem F cgs_lowObj ((L I C class) (bound o w set)) #"cgc_low L I C -> pr o w e. I -> o = mz \/ ~ paLT o C" (named `(Lsyl ,(inst '(o w)) anrr)))
		(define names #"cgc_low L I C /\ cgc_addrs I A")
		(define place #"(o = w /\ E. e pr o e e. I) /\ (o = mz \/ ~ paLT o C)")
		(theorem F cgs_addrAt ((I A class) (bound o w e set)) #"cgc_addrs I A -> pr o w e. A -> o = w /\ E. e pr o e e. I" (named `(bi1d (Lsyl ,(inst '(o w)) anr))))
		(theorem F cgs_addr1 ((L I C A class) (bound o w e set)) (str names " -> pr o w e. A -> " place)
			`(exp (iand ,(mps '(!! cgs_addrAt o w e) 'anlr 'anr) (Lmpd (Lsyl anr ,(mps '(!! cgs_addrAt o w e) 'anlr 'anr)) (!! opsElim e (exp ,(mps '(!! cgs_lowObj o e) (pth (up 2) 'anl) 'anr)))))))
		(theorem F cgs_addr ((L I C A class) (o w set) (bound e set)) (str names " -> pr o w e. A -> " place)
			(of-names `((a ,V) (z ,V)) '(imp (and (cgc_low L I C) (cgc_addrs I A)) (imp (wcel (pr a z) A)
				(and (and (= a z) (ex e (wcel (pr a e) I))) (or (= a (mz)) (not (paLT a C)))))) '(!! cgs_addr1 a z e)))
		(define object #"(x = yo_ofObj y /\ E. e pr y e e. I) /\ (y = mz \/ ~ paLT y C)")
		(define block #"paLT y C /\ E. s E. b (pr (pr s b) y e. L /\ x = yo_ofCode s b)")
		(theorem F cgs_blockLow ((L I C class) (x y set) (bound s b set)) #"cgc_low L I C -> E. s E. b (pr (pr s b) y e. L /\ x = yo_ofCode s b) -> paLT y C"
			(elim '(s b) (mps 'cgs_lowCode 'anl 'anrl)))
		(theorem F cgs_blockAny ((L F class) (x y set) (bound s b set)) #"yb_bits u40 y -> E. s E. b (pr (pr s b) y e. L /\ x = yo_ofCode s b) -> obl_any L F x y"
			(elim '(s b) 'cgs_anyCode))
		(theorem F cgs_kinds ((L I C A class) (x y set) (bound e s b set)) (str names #" -> obl_any L A x y -> yb_bits u40 y /\ ((" object #") \/ " block ")")
			(let* ((any '(Lsyl (!! cgs_anyE o s b) anr)) (it (mps '(!! cgs_addr e) (up 2) (fst (at 2 2)))) (same-name (fst (fst it))))
				`(exp (iand ,(fst any) (Lmpd ,(snd any) (eord
					,(elim '(o) `(orld (iand
						(iand (mEqTrd ,(snd (at 2 2)) (Lsyl xEq2 ,same-name)) (Lmpd ,(snd (fst it)) (!! eximd e (exp (sylc xElL (Lsyl xEq1 (Lsyl ,same-name anl)) anr)))))
						(Lmpd ,(snd it) (eord
							(exp (orld (mEqTrd (opsSym (Lsyl ,same-name anl)) anr)))
							(exp (orrd (mpbid (noteqd (Lsyl word_ltCongL (Lsyl ,same-name anl))) anr))))))))
					(exp (orrd (iand ,(mps '(!! cgs_blockLow s b) (pth (up 2) 'anl) 'anr) anr)))))))))
		(theorem F pub cgc_sendLow ((L C A I F class) (x y set)) #"(cgc_low L I C /\ cgc_addrs I A) /\ cgc_map I F -> obl_any L A x y /\ paLT y C -> obl_any L F x y"
			`(exp (Lmpd ,(mps '(!! cgs_kinds e s b) 'anll 'anrl) (exp (Lmpd anrr (eord
				(exp (Lmpd anrr (eord
					(exp (Lsyl cgs_anyObj (iand ,(fst (at 4 2)) (iand
						(sylc xElL (Lsyl congr_pr (iand (opsSym anr) (opsSym anr))) (Lsyl cgi_mapNull ,(pth (up 4) 'anr))) ,(pth (at 4 3) 'anl 'anl)))))
					(exp (sylc absurd anr ,(snd (at 4 1)))))))
				(exp ,(mps '(!! cgs_blockAny s b) (fst (at 3 2)) 'anrr))))))))

		# --An object has its copy's address below octet 0, or else its counts
		(theorem F cgs_hasObj1 ((L I C class) (bound y e r b s d set)) #"cgc_low L I C /\ cgc_sound I -> ~ paLT y C -> E. e pr y e e. I -> E. r E. b E. s E. d cgc_obj I y r b s d"
			`(exp (!! opsElim e (exp ,(mps '(!! cgs_objOf y e r b s d) (pth (up 2) 'anr)
				`(iand anr (mtd anlr (exp (mpbird (Lsyl word_ltCongL anr) (Lsyl cgs_lowPos ,(pth (up 3) 'anl)))))))))))
		(theorem F cgs_hasObj ((L I C class) (bound y e r b s d set)) #"cgc_low L I C /\ cgc_sound I -> ~ paLT y C /\ E. e pr y e e. I -> E. r E. b E. s E. d cgc_obj I y r b s d"
			`(exp ,(mps '(!! cgs_hasObj1 y e r b s d) 'anl 'anrl 'anrr)))
		(theorem F cgs_target ((U L C A I F O P T E X Y S G class) (x set) (bound y r b s d e j k set))
			(str inv #" -> obl_any L A x y /\ ~ paLT y C -> x = yo_ofObj y /\ E. r E. b E. s E. d cgc_obj I y r b s d")
			`(exp (Lmpd ,(mps '(!! cgs_kinds e j k) '(Lsyl (iand cgi_low cgi_addrs) (Lsyl cgi_facts anl)) 'anrl) (exp (Lmpd anrr (eord
				(exp (iand (Lsyl anl anrl) ,(mps '(!! cgs_hasObj y e r b s d) `(Lsyl (iand cgi_low cgi_sound) (Lsyl cgi_facts ,(up 3))) `(iand ,(snd (at 3 1)) (Lsyl anr anrl)))))
				(exp (sylc absurd ,(snd (at 3 1)) anrl))))))))
		(theorem F cgs_objNat ((U L A I F class) (bound v r b s d q m h n set)) (str "cgc_olds U L A I F -> cgc_obj I v r b s d" #" -> pNat r /\ pNat b")
			`(exp (iand (Lmpd (Lsyl anr (imp (!! cgi_objTile v r b s d q m h n))) ,(elim '(q m) '(Lsyl anr (Lsyl anl (Lsyl cgi_tileNat anr))))) (Lsyl anl (imp (!! cgi_objTile v r b s d q m h n))))))
		(theorem F cgs_headNot ((R B H class)) #"cgc_head R B H /\ (pNat R /\ pNat B) -> ~ paLT H u8000000000000000" (proof (by lia :cert ((0 -1)))))
		(theorem F cgs_old1 ((U L C A I F O P T E X Y S G class) (x set) (bound y r b s d z h q e n k set))
			(str inv #" -> obl_any L A x y /\ ~ paLT y C -> E. z E. h ((pAdd z u8 = y /\ cgc_word U z h) /\ (paLT h u8000000000000000 -> obl_any L F x h))")
			(let* ((olds (λ (d) `(Lsyl cgi_olds ,(up d)))))
				`(exp (Lmpd (Lsyl anr (imp (!! cgs_target y r b s d e j k))) ,(elim '(r b s d)
					`(Lmpd (Lsyl anr ,(mps '(!! cgi_oldAt y r b s d e n) (olds 2) 'anr)) ,(elim '(e)
						`(Lmpd (Lsyl (!! cgs_headE q) anrl) ,(elim '(q) (put-names '() `((z ,V) (h ,V)) (λ (lf eq)
							(lf '(and (and (= (pAdd z (u8)) y) (cgc_word U z h)) (imp (paLT h (u8000000000000000)) (obl_any L F x h))) `(iand anr
								(exp (Lmpd ,(snd (at 5 3)) (eord
									(exp (Lsyl cgs_anyObj (iand ,(pth (at 6 4) 'anr '(Lsyl cgs_wordBits Lid)) (iand anr (Lsyl anl ,(mps '(!! cgs_target y r1 b1 s1 d1 e1 j k) (up 6) (at 6 1)))))))
									(exp (sylc absurd (Lsyl cgs_headNot (iand anrr ,(mps '(!! cgs_objNat y r b s d q z h n) (olds 6) (at 6 2)))) anlr))))))))))))))))))
		(theorem F pub cgc_sendOld ((U L C A I F O P T E X Y S G class) (x y set) (bound z h set))
			(str inv #" -> obl_any L A x y /\ ~ paLT y C -> E. z E. h ((pAdd z u8 = y /\ cgc_word U z h) /\ (paLT h u8000000000000000 -> obl_any L F x h))")
			(of-names `((a ,V)) '(imp (cgc_inv U L C A I F O P T E X Y S G) (imp (and (obl_any L A x a) (not (paLT a C)))
				(ex z (ex h (and (and (= (pAdd z (u8)) a) (cgc_word U z h)) (imp (paLT h (u8000000000000000)) (obl_any L F x h)))))))
				'(!! cgs_old1 a r b s d z h q e n k)))))
