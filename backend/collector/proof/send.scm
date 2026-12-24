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
		(only (backend collector proof keeps) eight corners)
		(prefix (only (backend collector proof stores) F base can)backend/collector/proof/stores:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/send"))
		(import-unit F backend/collector/proof/room:F)
		(import-unit F backend/collector/proof/stores:F)
		(define F (congr-lemmas F '((cgc_inv 14 #t))))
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
				'(!! cgs_old1 a r b s d z h q e n k)))

		# --Else it has none
		(define inner '(v1 n1 r1 b1 s1 d1 q1 m1 i1 w1 c1 f1 t1 e1 u1 k1 l1 j1 a1 h1))
		(theorem F cgs_headNat ((U L A I F H class) (bound y r b s d q m h n set)) #"cgc_olds U L A I F /\ cgc_obj I y r b s d -> pAdd H u8 = y -> pNat H"
			`(exp (Lmpd (Lsyl anr (Lsyl (imp (!! cgi_objTile y r b s d q m h n)) anl)) ,(elim '(q m) '(Lsyl cgs_addNat (iand anr anlr))))))
		(theorem F cgs_samePlace_ ((H Q V class)) #"(pNat H /\ pNat Q) /\ (pAdd H u8 = V /\ pAdd Q u8 = V) -> H = Q" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F cgs_sameWord ((U H Q V X Y class)) #"(pNat H /\ pNat Q) /\ ((pAdd H u8 = V /\ cgc_word U H X) /\ (pAdd Q u8 = V /\ cgc_word U Q Y)) -> X = Y"
			`(sylc abp_loadUniq ,(pth 'anr 'anl 'anr)
				(mpbird ,(congr 'congr_cgc_word same `(Lsyl cgs_samePlace_ (iand anl (iand ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anr 'anl)))) same) ,(pth 'anr 'anr 'anr))))
		(theorem F cgs_high_ ((E G H class)) #"((pNat H /\ (pNat G /\ pNat E)) /\ (~ paLT E G /\ ~ paLT u800000000000 E)) /\ ~ paLT G H -> paLT H u8000000000000000" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F cgs_top ((U C O P T E class) (bound n m set)) #"cgc_halves U C O P T E -> ~ paLT u800000000000 E" (named `(!! eex n (!! eex m ,(pth 'anr 'anr 'anr 'anr)))))
		(theorem F cgs_known ((U L C A I F O P T E X Y S G class) (bound k set)) (str inv #" -> ((cgc_map I F /\ cgc_sound I) /\ (cgc_copies U L I F T X Y S G /\ pNat G)) /\ ((pNat T /\ pNat E) /\ (~ paLT E G /\ ~ paLT u800000000000 E))")
			(let ((room '(Lsyl (!! cgk_room k) (!! cgi_free k))))
				(named `(iand (iand (iand cgi_map (Lsyl cgi_sound cgi_facts)) (iand cgi_copies ,(fst room))) (iand (Lsyl anr (Lsyl cgk_ends cgi_halves)) (iand ,(snd room) (Lsyl cgs_top cgi_halves)))))))
		(theorem F cgs_noHigh ((U L C A I F O P T E X Y S G class) (bound y h v1 n1 r1 b1 s1 d1 q1 m1 i1 w1 c1 f1 t1 e1 u1 k1 l1 j1 a1 set))
			(str inv #" /\ (pNat h /\ ~ paLT h u8000000000000000) -> ~ pr y h e. F")
			(let ((k (λ (d . path) (apply pth (cons `(Lsyl (!! cgs_known k1) ,(pth (up d) 'anl)) path)))))
				`(mtd ,(pth 'anr 'anr) (exp (Lmpd ,(mps '(!! cgn_ran y h e1 r1 b1 s1 d1 q1 m1 c1 f1 t1 i1 u1 k1 l1 j1) (k 1 'anl) 'anr) (eord
					(exp (mpbird (Lsyl word_ltCongL anr) (La1i ,(bkM-lt 0 (expt 2 63)))))
					(exp (Lsyl cgs_high_ (iand (iand (iand ,(pth (up 2) 'anr 'anl) (iand ,(k 2 'anl 'anr 'anr) ,(k 2 'anr 'anl 'anr))) ,(k 2 'anr 'anr)) anr)))))))))
		(define asked #"(obl_any L A x y /\ ~ paLT y C) /\ ((pAdd z u8 = y /\ cgc_word U z h) /\ ~ paLT h u8000000000000000)")
		(theorem F cgs_noneI ((F W class) (bound n set)) #"~ E. n pr W n e. F -> cgr_none F W" 'Lid)
		(define fresh "(cgc_obj I y r0 b0 s0 d0 /\\ ((cgr_none F y /\\ pNat z) /\\ cgc_head r0 b0 h))")
		(theorem F cgs_noCopy1 ((U L C A I F O P T E X Y S G class) (bound y z h r0 b0 s0 d0 k q n e j v1 n1 r1 b1 s1 d1 q1 m1 i1 w1 c1 f1 t1 e1 u1 k1 l1 j1 a1 h1 set))
			(str "(" inv #" /\ cgc_obj I y r0 b0 s0 d0) /\ ((pAdd z u8 = y /\ cgc_word U z h) /\ ~ paLT h u8000000000000000) -> (cgr_none F y /\ pNat z) /\ cgc_head r0 b0 h")
			(let* ((olds (λ (d) `(Lsyl cgi_olds ,(pth (up d) 'anl 'anl)))) (obj (λ (d) (pth (up d) 'anl 'anr))) (asks (λ (d) (pth (up d) 'anr))) (nat (λ (d p) (mps '(!! cgs_headNat y r0 b0 s0 d0 q1 m1 h1 n1) `(iand ,(olds d) ,(obj d)) p)))
					(nat-z (λ (d) (nat d (pth (asks d) 'anl 'anl)))) (same-word (λ (d) `(Lsyl cgs_sameWord (iand (iand ,(nat d (fst (at d 2))) ,(nat-z d)) (iand ,(at d 2) ,(fst (asks d))))))))
				`(Lmpd (Lsyl anr ,(mps '(!! cgi_oldAt y r0 b0 s0 d0 k n) (olds 0) (obj 0))) ,(elim '(k) `(Lmpd (Lsyl (!! cgs_headE q) anrl) ,(elim '(q) `(Lmpd ,(snd (at 2 1)) (eord
					(exp (sylc absurd
						(Lsyl (!! cgs_noHigh y h ,@(reverse (cdr (reverse inner)))) (iand ,(pth (up 3) 'anl 'anl) (iand (Lsyl (Lsyl anl anr) (Lsyl cgs_wordBits ,(pth (asks 3) 'anl 'anr))) ,(snd (asks 3)))))
						(sylc xElL (Lsyl xEq2 ,(same-word 3)) anr)))
					(exp (iand (iand (Lsyl (!! cgs_noneI n) anrl) ,(nat-z 3)) (mpbid ,(congr 'congr_cgc_head same same (same-word 3)) anrr)))))))))))

		# --Its place, and the 3 stores
		(define base backend/collector/proof/stores:base)
		(define can backend/collector/proof/stores:can)
		(theorem F cgs_tileE ((V R B Q N class) (bound c set)) #"cgc_tile V R B Q N -> E. c (cgc_round B c /\ obl_region V R c Q N)" 'Lid)
		(define sized #"((pNat N /\ N = pAdd (pAdd G u8) (pMul u8 R)) /\ (pNat J /\ J = pAdd N C))")
		(theorem F cgs_newTile_ ((V R C Q M G N J class)) (str #"(pNat G /\ obl_region V R C Q M) /\ " sized #" -> (((pNat N /\ pNat R) /\ (pNat C /\ (pNat G /\ pNat M))) /\ (pAdd (pAdd G (pMul u8 R)) u8 = N /\ pAdd G M = pAdd N C)) /\ (pNat J /\ pAdd G M = J)")
			(proof (by lia :cert ((#false (((2 -1)) ((2 -1) (1 1) (0 -1)))) (#false ((3 -1) (1 1) (2 -1) (0 -1)))))))
		(theorem F cgs_newTile ((V R C Q M G N J class)) (str #"(pNat G /\ obl_region V R C Q M) /\ " sized #" -> obl_region N R C G M /\ (pNat J /\ pAdd G M = J)") 'cgs_newTile_)
		(define has (str "((" inv #" /\ (cgc_obj I y r0 b0 s0 d0 /\ ((cgr_none F y /\ pNat z0) /\ cgc_head r0 b0 h0))) /\ pAdd z0 u8 = y) /\ ((cgc_round b0 c0 /\ obl_region y r0 c0 q0 m0) /\ ((pNat n0 /\ n0 = pAdd (pAdd G u8) (pMul u8 r0)) /\ (pNat J /\ J = pAdd n0 c0)))"))
		(theorem F cgs_newBase ((U L C A I F O P T E X Y S G J class) (n0 m0 z0 h0 q0 set) (bound y r0 b0 s0 d0 c0 q m h n k set))
			(str has " -> " base)
			(let* ((h (λ path (apply pth path))) (inv-of (h 'anl 'anl 'anl)) (obj (h 'anl 'anl 'anr 'anl)) (none (h 'anl 'anl 'anr 'anr 'anl 'anl)) (nat-z (h 'anl 'anl 'anr 'anr 'anl 'anr))
					(known `(Lsyl (!! cgs_known k) ,inv-of)) (nat-g (pth known 'anl 'anr 'anr)) (olds `(Lsyl cgi_olds ,inv-of)) (nat-b (snd (mps '(!! cgs_objNat y r0 b0 s0 d0 q m h n) olds obj)))
					(shape `(Lsyl cgs_newTile (iand (iand ,nat-g ,(h 'anr 'anl 'anr)) ,(h 'anr 'anr)))) (tile (λ (reg) `(Lsyl (!! cgi_tileI c0) (iand ,(h 'anr 'anl 'anl) ,reg)))) (old-tile (tile (h 'anr 'anl 'anr)))
					(room `(mpbid (noteqd (Lsyl ordLtCongR ,(snd (snd shape)))) ,(mps '(!! cgc_room n) inv-of `(iand (iand ,obj (Lsyl (!! cgr_noneE n) ,none)) ,old-tile))))
					(new-room `(iand ,(tile (fst shape)) (iand ,(snd shape) ,room))))
				`(iand (iand (iand (Lsyl cgk_coreOf ,inv-of) (iand (iand ,obj ,none) ,nat-b))
						(iand ,new-room (iand (iand ,nat-g (iand (Lsyl (Lsyl anr anr) (Lsyl cgi_tileNat ,old-tile)) ,(pth known 'anr 'anl 'anr)))
							(iand ,(snd new-room) (Lsyl cgs_big (iand (iand ,nat-b ,old-tile) (Lsyl anr ,(mps '(!! cgs_objSome y r0 b0 s0 d0) (pth known 'anl 'anl 'anr) obj))))))))
					(iand ,(h 'anl 'anl 'anr 'anr 'anr) (iand ,nat-z ,(h 'anl 'anr))))))
		(define word #"(yb_bits u40 y /\ cgc_word U z0 h0)")
		(theorem F cgs_newBits_ ((N C J E class)) #"((pNat N /\ pNat C) /\ (pNat J /\ pNat E)) /\ ((J = pAdd N C /\ ~ paLT E J) /\ ~ paLT u800000000000 E) -> pNat N /\ paLT N u1000000000000" (proof (by lia :cert (#false ((0 -1) (1 1) (2 1))))))
		(theorem F cgs_newCan ((U L C A I F O P T E X Y S G J class) (n0 m0 z0 h0 q0 set) (bound y r0 b0 s0 d0 c0 q m h n k set))
			(str "(" has ") /\\ " word " -> " can)
			(let* ((known `(Lsyl (!! cgs_known k) ,(pth 'anl 'anl 'anl 'anl))) (at-base (λ path (apply pth (cons '(Lsyl (!! cgs_newBase y r0 b0 s0 d0 c0 q m h n k) anl) path)))))
				`(iand (iand (Lsyl anl anr) (Lsyl (Lsyl cgs_wordBits anr) anr)) (iand
					(Lsyl obl_bits48 (Lsyl cgs_newBits_ (iand
						(iand (iand ,(pth 'anl 'anr 'anr 'anl 'anl) ,(pth 'anl 'anr 'anl 'anr '(Lsyl anl (Lsyl anr anl)))) (iand ,(pth 'anl 'anr 'anr 'anr 'anl) ,(pth known 'anr 'anl 'anr)))
						(iand (iand ,(pth 'anl 'anr 'anr 'anr 'anr) ,(at-base 'anl 'anr 'anl 'anr 'anr)) ,(pth known 'anr 'anr 'anr)))))
					(Lsyl anr (Lsyl anl (Lsyl anr anr)))))))
		(define done #"((mem_raw_storeRel U G u8 y u /\ (mem_raw_storeRel u (pAdd G u8) u8 h0 v /\ mem_raw_storeRel v z0 u8 n0 w)) /\ (cgc_inv w L C A I (yb_set F y n0) O P T E X Y S J /\ obl_any L (yb_set F y n0) x n0))")
		(theorem F cgs_newDone ((L C A I F O P T E X Y S G J class) (U x set) (bound y r0 b0 s0 d0 n0 m0 z0 h0 u v w v1 n1 r1 b1 s1 d1 q1 m1 i1 w1 c1 f1 t1 e1 u1 k1 l1 j1 a1 h1 q0 c0 set))
			(str "((" has ") /\\ " word #") /\ x = yo_ofObj y -> E. u E. v E. w " done)
			(let ((base-of `(Lsyl (!! cgs_newBase y r0 b0 s0 d0 c0 q1 m1 h1 n1 k1) anll)) (can-of `(Lsyl (!! cgs_newCan y r0 b0 s0 d0 c0 q1 m1 h1 n1 k1) anl)))
				`(Lmpd (Lsyl (!! cgw_some y r0 b0 s0 d0 n0 m0 z0 h0 u v w ,@inner ,V) (iand (iand ,base-of (Lsyl (!! cgi_free k1) ,(pth 'anl 'anl 'anl 'anl 'anl))) ,can-of))
					(!! eximd u (!! eximd v (!! eximd w (exp (iand anrl (iand anrr
						(Lsyl cgs_anyObj (iand (Lsyl ,(pth 'Lid 'anr 'anl) (Lsyl ,can-of anl)) (iand (La1i cgn_new) (Lsyl anr anl)))))))))))))
		# what the theorem says, with names for the word, its place and its content
		(define (new-body y z h)
			`(and (and (and (and (and (and (pNat r) (pNat b)) (cgc_head r b ,h)) (cgc_round b c)) (and (= (pAdd (pAdd G (u8)) (pMul (u8) r)) n) (= (pAdd n c) g))) (not (paLT E g)))
				(ex u (ex v (ex w (and (and (mem_raw_storeRel U G (u8) ,y u) (and (mem_raw_storeRel u (pAdd G (u8)) (u8) ,h v) (mem_raw_storeRel v ,z (u8) n w)))
					(and (cgc_inv w L C A I (yb_set F ,y n) O P T E X Y S g) (obl_any L (yb_set F ,y n) x n))))))))
		(define (new-goal y z h) `(ex r (ex b (ex c (ex n (ex g ,(new-body y z h)))))))
		(define (new-text y z h)
			(str "(obl_any L A x " y #" /\ ~ paLT " y #" C) /\ ((pAdd " z " u8 = " y #" /\ cgc_word U " z " " h #") /\ ~ paLT " h " u8000000000000000) -> "
				#"E. r E. b E. c E. n E. g ((((((pNat r /\ pNat b) /\ cgc_head r b " h #") /\ cgc_round b c) /\ (pAdd (pAdd G u8) (pMul u8 r) = n /\ pAdd n c = g)) /\ ~ paLT E g) /\ "
				"E. u E. v E. w ((mem_raw_storeRel U G u8 " y #" u /\ (mem_raw_storeRel u (pAdd G u8) u8 " h #" v /\ mem_raw_storeRel v " z #" u8 n w)) /\ "
				"(cgc_inv w L C A I (yb_set F " y #" n) O P T E X Y S g /\ obl_any L (yb_set F " y " n) x n)))"))
		(theorem F cgs_new1 ((L C A I F O P T E X Y S G class) (U x set) (bound y z0 h0 r b c n g u v w r0 b0 s0 d0 m0 q0 c0 n0 g0 k0 v1 n1 r1 b1 s1 d1 q1 m1 i1 w1 c1 f1 t1 e1 u1 k1 l1 j1 a1 h1 set))
			(str inv " -> " (new-text "y" "z0" "h0"))
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (inv-at (λ (d) (g d 'anl))) (obj (λ (d) (at d 1))) (olds (λ (d) `(Lsyl cgi_olds ,(inv-at d))))
					(target (mps '(!! cgs_target y r0 b0 s0 d0 e1 j1 k1) 'anl 'anrl)) (nat-of (λ (p) `(iand (Lsyl indNatCv (Lsyl anl ,p)) (Lsyl anr ,p))))
					(nat-r (λ (d) (fst (mps '(!! cgs_objNat y r0 b0 s0 d0 q1 m1 h1 n1) (olds d) (obj d)))))
					(no-copy `(Lsyl (!! cgs_noCopy1 y z0 h0 r0 b0 s0 d0 k0 q0 n0 g0 m0 ,@inner) (iand (iand ,(inv-at 5) ,(obj 5)) ,(g 5 'anr 'anr))))
					(has-it `(iand (iand (iand ,(inv-at 5) (iand ,(obj 5) ,no-copy)) ,(g 5 'anr 'anr 'anl 'anl)) (iand ,(at 5 3) (iand ,(nat-of (at 5 4)) ,(nat-of (at 5 5))))))
					(word-of `(iand (Lsyl anl (Lsyl (!! cgs_anyE k1 r1 b1) ,(g 5 'anr 'anl 'anl))) ,(g 5 'anr 'anr 'anl 'anr))))
				`(exp (Lmpd (Lsyl anr ,target) ,(elim '(r0 b0 s0 d0)
					`(Lmpd (Lsyl anr ,(mps '(!! cgi_objTile y r0 b0 s0 d0 q0 m0 h1 n1) (olds 1) (obj 1))) ,(elim '(q0 m0)
						`(Lmpd (Lsyl (!! cgs_tileE c0) anr) ,(elim '(c0)
							`(!! opsUseNat n0 (sylc pAddNat (sylc pAddNat (Lsyl anr (Lsyl anr (Lsyl anl (Lsyl (!! cgs_known k1) ,(inv-at 3))))) ,eight) (sylc pMulNat ,eight ,(nat-r 3)))
								(!! opsUseNat g0 (sylc pAddNat (Lsyl indNatCv anrl) (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anr ,(at 4 3))))))
									,(put-names '() `((r ,V) (b ,V) (c ,V) (n ,V) (g ,V)) (λ (lf eq) (lf (new-body 'y 'z0 'h0)
										`(iand (iand (iand (iand (iand ,(mps '(!! cgs_objNat y r0 b0 s0 d0 q1 m1 h1 n1) (olds 5) (obj 5)) (Lsyl anr ,no-copy)) (Lsyl anl ,(at 5 3))) (iand (opsSym (Lsyl anr ,(at 5 4))) (opsSym (Lsyl anr ,(at 5 5)))))
												(Lsyl ,(pth 'anl 'anr 'anl 'anr 'anr) (Lsyl (!! cgs_newBase y r0 b0 s0 d0 c0 q1 m1 h1 n1 k1) ,has-it)))
											(Lsyl (!! cgs_newDone y r0 b0 s0 d0 n0 m0 z0 h0 u v w ,@inner q0 c0) (iand (iand ,has-it ,word-of) (Lsyl (Lsyl anl ,target) ,(up 5)))))))))))))))))))
		(theorem F pub cgc_sendNew ((L C A I F O P T E X Y S G class) (U x y z h set) (bound r b c n g u v w set))
			(str inv " -> " (new-text "y" "z" "h"))
			(of-names `((y2 ,V) (z2 ,V) (h2 ,V)) `(imp (cgc_inv U L C A I F O P T E X Y S G) (imp (and (and (obl_any L A x y2) (not (paLT y2 C)))
					(and (and (= (pAdd z2 (u8)) y2) (cgc_word U z2 h2)) (not (paLT h2 (u8000000000000000))))) ,(new-goal 'y2 'z2 'h2)))
				`(!! cgs_new1 y2 z2 h2 r b c n g u v w r0 b0 s0 d0 m0 q0 c0 n0 g0 k0 ,@inner)))

		# --The word below octet 0 is in the old half, and no slot
		(define old-word #"(obl_any L A x y /\ ~ paLT y C) /\ (pAdd z u8 = y /\ cgc_word U z h)")
		(define old-goal '(and (and (obl_any L A x y1) (not (paLT y1 C))) (and (= (pAdd z (u8)) y1) (cgc_word U z h))))
		(theorem F cgs_off1 ((U L C A I F O P T E X Y S G class) (x z h set) (bound y r b s d q m k n e j c set))
			(str inv #" -> (obl_any L A x y /\ ~ paLT y C) /\ (pAdd z u8 = y /\ cgc_word U z h) -> pNat z /\ (~ paLT z O /\ ~ paLT P (pAdd z u8))")
			(let ((it (λ (p) `(Lsyl ,p ,(pth (up 1) 'anl)))))
				`(exp (Lmpd (Lsyl anr ,(mps '(!! cgs_target y r b s d e j k) 'anl 'anrl)) ,(elim '(r b s d)
					(let ((olds (it 'cgi_olds)) (sum (pth (up 1) 'anr 'anr 'anl)))
						(mps '(!! cgw_oldWord y r b s d q m k n) `(iand (iand (iand ,olds ,(it '(Lsyl cgi_apart cgi_facts))) ,(it '(Lsyl anl (Lsyl (!! cgk_ends n m) cgi_halves)))) anr)
							`(iand ,(mps '(!! cgs_headNat y r b s d q m k n) `(iand ,olds anr) sum) ,sum))))))))
		(theorem F pub cgc_sendOff ((U L C A I F O P T E X Y S G class) (x y z h set))
			(str inv " -> " old-word #" -> pNat z /\ (~ paLT z O /\ ~ paLT P (pAdd z u8))")
			(of-names `((y1 ,V)) `(imp (cgc_inv U L C A I F O P T E X Y S G) (imp ,old-goal (and (pNat z) (and (not (paLT z O)) (not (paLT P (pAdd z (u8))))))))
				'(!! cgs_off1 y1 r b s d q m k n e j c)))
		(define F (congr-lemmas F '((cgc_hole 9 #t) (obl_clear 4 #t))))
		(theorem F cgs_holeNat ((I F X Y M Q R K Z class) (bound v n b s d set)) #"cgc_hole I F X Y M Q R K Z -> (pNat R /\ pNat K) /\ (pNat Q /\ pNat Y)"
			(named `(!! eex v (!! eex n (!! eex b (!! eex s (!! eex d (Lsyl
				(iand (iand (Lsyl anr anll) (Lsyl anl (Lsyl anr anl))) obl_regionNat) ,(pth 'anr 'anr 'anl 'anl)))))))))
		(theorem F cgs_ownSlots_ ((V R K Q Y H class)) #"obl_region V R K Q Y /\ (pNat H /\ pAdd H u8 = V) -> ~ paLT H (pAdd Q (pMul u8 R))" (proof (by lia :cert ((0 1) (2 -1)))))
		(theorem F cgs_slotsIn_ ((V R K Q Y class)) #"obl_region V R K Q Y -> (pNat Q /\ pNat (pMul u8 R)) /\ (~ paLT Q Q /\ ~ paLT (pAdd Q Y) (pAdd Q (pMul u8 R)))" (proof (by lia :cert (#false (#false ((0 1) (1 -1)))))))
		(theorem F cgs_slotsIn ((V R K Q Y class)) #"obl_region V R K Q Y -> obl_within Q (pMul u8 R) Q Y" 'cgs_slotsIn_)
		(theorem F cgs_clear2 ((U L A I F O P H class) (bound y v r0 b s d k0 q0 m0 w c f t e u l m h n set))
			#"((cgc_olds U L A I F /\ cgc_apart I O P) /\ (cgc_obj I y w c f t /\ pAdd H u8 = y)) /\ (cgc_obj I v r0 b s d /\ (cgc_round b k0 /\ obl_region v r0 k0 q0 m0)) -> obl_clear q0 (pMul u8 r0) H u8"
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (olds (g 0 'anl 'anl 'anl)) (obj-y (g 0 'anl 'anr 'anl)) (sum (g 0 'anl 'anr 'anr)) (reg (λ (d) (g d 'anr 'anr 'anr)))
					(nat-h (λ (d) `(Lsyl ,(mps '(!! cgs_headNat y w c f t u m h n) `(iand ,olds ,obj-y) sum) ,(up d)))) (tile (λ (d) `(Lsyl (!! cgi_tileI k0) ,(g d 'anr 'anr)))))
				`(casesd
					(exp (orld (Lsyl cgs_ownSlots_ (iand ,(reg 1) (iand ,(nat-h 1) (mEqTrd (Lsyl ,sum ,(up 1)) (opsSym anr)))))))
					(exp (Lmpd (Lsyl anr ,(mps '(!! cgi_objTile y w c f t u m h n) `(Lsyl ,olds ,(up 1)) `(Lsyl ,obj-y ,(up 1)))) ,(elim '(u m)
						(mps 'obl_clearIn `(iand (Lsyl ,(pth 'anr) (Lsyl cgi_tileNat ,(tile 2))) (Lsyl anr (Lsyl cgi_tileNat anr))) `(Lsyl cgs_slotsIn ,(reg 2))
							`(Lsyl cgs_below (iand anr (iand ,(nat-h 2) (Lsyl ,sum ,(up 2)))))
							(mps '(!! cgi_apartClear v r0 b s d q0 m0 y w c f t u m) (g 2 'anl 'anl 'anr) `(iand ,(g 2 'anr 'anl) ,(tile 2)) `(iand (Lsyl ,obj-y ,(up 2)) anr) (at 2 1)))))))))
		(theorem F cgs_clear1 ((U L C A I F O P T E X Y S G M Z X2 class) (x z h set) (bound y v r0 b s d k0 q0 m0 w c f t e u l m k n j set))
			(str "(" inv #" /\ cgc_hole I F X2 m0 M q0 r0 k0 Z) -> (obl_any L A x y /\ ~ paLT y C) /\ (pAdd z u8 = y /\ cgc_word U z h) -> obl_clear q0 (pMul u8 r0) z u8")
			(named `(exp (Lmpd (Lsyl anr ,(mps '(!! cgs_target y w c f t e j k) 'anll 'anrl)) ,(elim '(w c f t) `(Lmpd ,(pth (up 1) 'anl 'anr) ,(elim '(v n b s d)
				`(Lsyl (!! cgs_clear2 y v r0 b s d k0 q0 m0 w c f t e u l m k n) (iand
					(iand (Lsyl (iand cgi_olds (Lsyl cgi_apart cgi_facts)) ,(pth (up 2) 'anl 'anl)) (iand ,(at 2 1) ,(pth (up 2) 'anr 'anr 'anl)))
					(iand ,(pth 'anr 'anl 'anr) (iand ,(pth 'anr 'anr 'anl 'anr) ,(pth 'anr 'anr 'anr 'anl 'anl))))))))))))
		(theorem F cgs_clear0 ((U L C A I F O P T E X Y S G M Z X2 class) (x y z h set) (bound r0 k0 q0 m0 set))
			(str inv #" /\ cgc_hole I F X2 m0 M q0 r0 k0 Z -> " old-word " -> obl_clear q0 (pMul u8 r0) z u8")
			(of-names `((y1 ,V)) `(imp (and (cgc_inv U L C A I F O P T E X Y S G) (cgc_hole I F X2 m0 M q0 r0 k0 Z)) (imp ,old-goal (obl_clear q0 (pMul (u8) r0) z (u8))))
				'(!! cgs_clear1 y1 v r0 b s d k0 q0 m0 w c f t e u l m k n j)))
		(theorem F pub cgc_sendClear ((U L C A I F O P T E X Y S G M Q R K Z class) (x y z h set))
			(str inv #" /\ cgc_hole I F X Y M Q R K Z -> " old-word " -> obl_clear Q (pMul u8 R) z u8")
			(let* ((nat (λ (d . path) `(Lsyl ,(apply pth (cons '(Lsyl (!! cgs_holeNat v n b s d) anr) path)) ,(up d)))) (eq (λ (i) (snd (at 4 i)))))
				`(!! opsUseNat r0 ,(nat 0 'anl 'anl) (!! opsUseNat k0 ,(nat 1 'anl 'anr) (!! opsUseNat q0 ,(nat 2 'anr 'anl) (!! opsUseNat m0 ,(nat 3 'anr 'anr)
					(mpbid (imeqd (La1i Lbiid) ,(congr 'congr_obl_clear (eq 3) (congr 'congr_pMul same (eq 1)) same same))
						(Lsyl (!! cgs_clear0 r0 k0 q0 m0) (iand ,(pth (up 4) 'anl) (mpbird ,(congr 'congr_cgc_hole same same same (eq 4) same (eq 3) (eq 1) (eq 2) same) ,(pth (up 4) 'anr)))))))))))

		# --A store to the copy that is being filled
		(define store2 "mem_raw_storeRel U Q u8 H U2")
		(theorem F cgs_newFree_ ((Q X Y S G T E class)) (str corners #" /\ obl_within Q u8 X Y -> ~ paLT G (pAdd Q u8)") (proof (by lia :cert ((5 1) (0 1) (2 1)))))
		(theorem F cgs_outFree_ ((Q X Y S G T E class)) (str corners #" /\ (pNat Q /\ ~ paLT T (pAdd Q u8)) -> ~ paLT G (pAdd Q u8)") (proof (by lia :cert ((4 1) (1 1) (0 1) (2 1)))))
		(theorem F pub cgc_invStore ((U L C A I F O P T E X Y S G Q H U2 class))
			(str inv #" -> pNat Q /\ (obl_within Q u8 X Y \/ cgc_off Q u8 O P /\ cgc_off Q u8 T E) -> " store2 " -> cgc_inv U2 L C A I F O P T E X Y S G")
			(let* ((inv-at (λ (d) (pth (up d) 'anl 'anl))) (core-at (λ (d . path) (apply pth (append (list `(Lsyl cgk_coreAll (Lsyl cgk_coreOf ,(inv-at d)))) path)))) (corner (λ (d) (core-at d 'anr 'anr)))
					(halves (λ (d) (core-at d 'anl 'anl 'anr))) (nat (λ (d) (pth (up d) 'anl 'anr 'anl))))
				(named `(exp (exp (Lsyl (!! cgk_invOf k) (iand
					(Lsyl cgk_core1 (iand (iand (Lsyl cgk_coreOf anll) (Lmpd ,(pth 'anl 'anr 'anr) (eord
						(exp (iand (Lsyl cgk_newOff (iand (iand (Lsyl anl (Lsyl cgk_ends ,(halves 1))) ,(corner 1)) (iand anr (Lsyl cgk_halvesOff ,(halves 1))))) (iand ,(nat 1) (orld anr))))
						(exp (iand (Lsyl anl anr) (iand ,(nat 1) (orrd (orrd (Lsyl anr anr))))))))) anr))
					,(mps '(!! cgw_freeKeep k) `(iand ,(nat 0) (iand anr (Lmpd ,(pth 'anl 'anr 'anr) (eord
							(exp (orld (Lsyl cgs_newFree_ (iand ,(corner 1) anr))))
							(exp (Lmpd (Lsyl anr anr) (eord
								(exp (orrd (orld anr)))
								(exp (orld (Lsyl cgs_outFree_ (iand ,(corner 2) (iand ,(nat 2) anr))))))))))))
						'(Lsyl (!! cgi_free k) anll)))))))))

		# --Sweeps
		(theorem F cgs_fillsFun ((S R class) (bound i x y set)) #"cgc_fills S R -> pr i x e. S -> pr i y e. S -> x = y" (named `(Lsyl ,(inst '(i x y)) anl)))
		(theorem F cgs_fillsBelow ((S R class) (bound i x set)) #"cgc_fills S R -> pr i x e. S -> word_below R i"
			(named `(exp (mpbid (Lsyl ,(inst '(i)) (Lsyl anr anl)) (Lsyl (!! iex x) anr)))))
		(define a-slot #"E. y (obl_any L A x y /\ cgc_word U (pAdd Q (pMul u8 i)) y)")
		(theorem F cgs_unsentAt ((U L A F Q D Z J class) (bound i x y set)) (str #"cgc_sweep U L A F Q D Z J -> pr i x e. Z /\ ~ paLT i J -> " a-slot) (named `(Lsyl ,(inst '(i x)) anl)))
		(theorem F cgs_sentAt ((U L A F Q D Z J class) (bound i x y set))
			#"cgc_sweep U L A F Q D Z J -> pr i x e. Z /\ paLT i J -> E. y (obl_any L F x y /\ cgc_word U (pAdd D (pMul u8 i)) y)" (named `(Lsyl ,(inst '(i x)) anr)))
		(theorem F cgs_sweepMake ((U L A F Q D Z J class) (bound i x y set))
			(str #"A. i A. x (pr i x e. Z /\ ~ paLT i J -> " a-slot #") /\ A. i A. x (pr i x e. Z /\ paLT i J -> E. y (obl_any L F x y /\ cgc_word U (pAdd D (pMul u8 i)) y)) -> cgc_sweep U L A F Q D Z J") (named 'Lid))
		(theorem F cgs_slotNat ((N Q class) (i set)) #"word_below N i /\ (pNat Q /\ pNat N) -> pNat (pAdd Q (pMul u8 i)) /\ pNat (pMul u8 N)"
			`(iand (sylc pAddNat (Lsyl anl anr) (sylc pMulNat ,eight (Lsyl indNatCv anll))) (sylc pMulNat ,eight (Lsyl anr anr))))
		(theorem F cgs_slotWithin_ ((N Q class) (i set)) #"word_below N i /\ (pNat Q /\ pNat N) -> (pNat (pAdd Q (pMul u8 i)) /\ pNat u8) /\ (~ paLT (pAdd Q (pMul u8 i)) Q /\ ~ paLT (pAdd Q (pMul u8 N)) (pAdd (pAdd Q (pMul u8 i)) u8))" (proof (by lia :cert (#false (#false ((0 8)))))))
		(theorem F cgs_slotWithin ((N Q class) (i set)) #"word_below N i /\ (pNat Q /\ pNat N) -> obl_within (pAdd Q (pMul u8 i)) u8 Q (pMul u8 N)" 'cgs_slotWithin_)
		# the word of a slot is as it was after a store that is clear of it
		(theorem F cgs_exKeep ((L A X U W P B H class) (bound y set))
			#"((pNat B /\ pNat P) /\ obl_clear B u8 P u8) /\ mem_raw_storeRel U B u8 H W -> E. y (obl_any L A X y /\ cgc_word U P y) -> E. y (obl_any L A X y /\ cgc_word W P y)"
			`(!! eximd y (exp (iand anrl ,(mps 'cgs_wordKeep 'anl 'anrr)))))
		(define far #"((word_below N i /\ (pNat Q /\ pNat N)) /\ (pNat B /\ obl_clear Q (pMul u8 N) B u8))")
		(theorem F cgs_farSlot ((N Q B class) (i set)) (str far #" -> (pNat B /\ pNat (pAdd Q (pMul u8 i))) /\ obl_clear B u8 (pAdd Q (pMul u8 i)) u8")
			'(iand (iand anrl (Lsyl anl (Lsyl cgs_slotNat anl))) (Lsyl cgs_clearIn (iand (iand (Lsyl cgs_slotWithin anl) anrr) (iand anrl (iand (Lsyl anl anlr) (Lsyl anr (Lsyl cgs_slotNat anl))))))))
		(theorem F pub cgc_sweepStore ((U L A F Q D Z N J B H U2 class))
			(str #"cgc_sweep U L A F Q D Z J /\ cgc_fills Z N -> ((pNat Q /\ pNat D) /\ (pNat N /\ pNat B)) /\ (obl_clear Q (pMul u8 N) B u8 /\ obl_clear D (pMul u8 N) B u8) -> "
				"mem_raw_storeRel U B u8 H U2 -> cgc_sweep U2 L A F Q D Z J")
			(let* ((h (λ path (apply pth (cons '(Lsyl anr (Lsyl anl anl)) path)))) (below (mps '(!! cgs_fillsBelow i x) (pth (up 3) 'anr) 'anrl))
					(keep (λ (nat clear p) (mps '(!! cgs_exKeep y) `(iand (Lsyl cgs_farSlot (iand (iand ,below (iand ,nat ,(h 'anl 'anr 'anl))) (iand ,(h 'anl 'anr 'anr) ,clear))) anlr) p))))
				`(exp (exp (Lsyl (!! cgs_sweepMake i x y) (iand
					,(all '(i x) `(exp ,(keep (h 'anl 'anl 'anl) (h 'anr 'anl) (mps '(!! cgs_unsentAt i x y) (pth (up 3) 'anl) 'anr))))
					,(all '(i x) `(exp ,(keep (h 'anl 'anl 'anr) (h 'anr 'anr) (mps '(!! cgs_sentAt i x y) (pth (up 3) 'anl) 'anr))))))))))
		(theorem F cgs_someOf ((F V class) (w set) (bound n set)) #"pr V w e. F -> E. n pr V n e. F" (put-names '() `((n ,V)) (λ (lf eq) (lf '(wcel (pr V n) F) 'Lid))))
		(theorem F cgs_moreAt ((F V N class) (o w set) (bound n set)) #"~ E. n pr V n e. F -> pr o w e. F -> pr o w e. yb_set F V N"
			`(exp (Lsyl (bi2i (obl_setAt ,V ,V)) (orrd (iand (mtd anl (exp (Lsyl (!! cgs_someOf n) (sylc xElL (Lsyl xEq1 anr) anlr)))) anr)))))
		(theorem F cgs_moreSet ((F V N class) (bound n o w set)) #"~ E. n pr V n e. F -> obl_more F (yb_set F V N)" (named (all '(o w) '(!! cgs_moreAt n))))
		(theorem F pub cgc_sweepMore ((U L A F Q D Z J V N class) (bound n set))
			#"cgc_sweep U L A F Q D Z J /\ ~ E. n pr V n e. F -> cgc_sweep U L A (yb_set F V N) Q D Z J"
			`(Lsyl (!! cgs_sweepMake i x y) (iand
				,(all '(i x) '(Lsyl (!! cgs_unsentAt i x y) anl))
				,(all '(i x) `(exp (Lmpd ,(mps '(!! cgs_sentAt i x y) 'anll 'anr) (!! eximd y (exp (iand ,(mps 'obl_valMore '(Lsyl (!! cgs_moreSet n o w) (Lsyl anr anll)) 'anrl) anrr)))))))))

		# --The next word of a sweep
		(define near #"((word_below N i /\ word_below N J) /\ (pNat Q /\ pNat D))")
		(theorem F cgs_nextLess1_ ((I J D class)) #"((pNat I /\ pNat J) /\ pNat D) /\ paLT I J -> ~ paLT (pAdd D (pMul u8 J)) (pAdd (pAdd D (pMul u8 I)) u8)" (proof (by lia :cert ((0 8)))))
		(theorem F cgs_nextAfter1_ ((I J D Q class)) #"((pNat I /\ pNat J) /\ pNat D) /\ (Q = D /\ ~ paLT I (ms J)) -> ~ paLT (pAdd Q (pMul u8 I)) (pAdd (pAdd D (pMul u8 J)) u8)" (proof (by lia :cert ((0 -1) (1 8)))))
		# the premise on `J` is on set variables that may be free
		(theorem F cgs_belowOf ((S R class) (J x set)) #"cgc_fills S R /\ pr J x e. S -> word_below R J"
			`(!! opsUse i (La1i ,V) (!! opsUse o (La1i ,V) (mpbid (aneqd (Lsyl bFin (Lsyl (bi1i mSetEq) anlr)) (Lsyl word_ltCongL anlr))
				,(mps '(!! cgs_fillsBelow i o) (pth (up 2) 'anl) `(sylc xElL (Lsyl congr_pr (iand (opsSym anlr) (opsSym anr))) ,(pth (up 2) 'anr)))))))
		(theorem F cgs_sameContent ((S R class) (J x o set)) #"cgc_fills S R -> pr J o e. S -> pr J x e. S -> o = x"
			(of-names `((i ,V) (x1 ,V) (y1 ,V)) '(imp (cgc_fills S R) (imp (wcel (pr i x1) S) (imp (wcel (pr i y1) S) (= x1 y1)))) '(!! cgs_fillsFun i x1 y1)))
		(theorem F cgs_nextLess_ ((N Q D class) (i J set)) (str near #" /\ paLT i J -> obl_clear (pAdd D (pMul u8 J)) u8 (pAdd D (pMul u8 i)) u8")
			'(orrd (Lsyl cgs_nextLess1_ (iand (iand (iand (Lsyl indNatCv (Lsyl anl (Lsyl anl anll))) (Lsyl indNatCv (Lsyl anl (Lsyl anr anll)))) (Lsyl anr anlr)) anr))))
		(theorem F cgs_nextAfter_ ((N Q D class) (i J set)) (str near #" /\ (Q = D /\ ~ paLT i (ms J)) -> obl_clear (pAdd D (pMul u8 J)) u8 (pAdd Q (pMul u8 i)) u8")
			'(orld (Lsyl cgs_nextAfter1_ (iand (iand (iand (Lsyl indNatCv (Lsyl anl (Lsyl anl anll))) (Lsyl indNatCv (Lsyl anl (Lsyl anr anll)))) (Lsyl anr anlr)) anr))))
		(theorem F cgs_notPast_ ((I J class)) #"(pNat I /\ pNat J) /\ paLT I (ms J) -> ~ paLT J I" (proof (by lia :cert ((0 1)))))
		(theorem F cgs_nextIs ((I J class)) #"(pNat I /\ pNat J) /\ (paLT I (ms J) /\ ~ paLT I J) -> I = J"
			'(Lmpd (Lsyl cgi_order anl) (eord (exp anr) (eord (exp (sylc absurd (Lsyl anr anlr) anr)) (exp (sylc absurd (Lsyl cgs_notPast_ (iand anll (Lsyl anl anlr))) anr))))))
		(theorem F cgs_nextSmall_ ((I J class)) #"(pNat I /\ pNat J) /\ ~ paLT I (ms J) -> ~ paLT I J" (proof (by lia :cert ((0 1)))))
		(theorem F pub cgc_sweepNext ((U L A F Q D Z N U2 class) (J x y set))
			(str #"cgc_sweep U L A F Q D Z J /\ cgc_fills Z N -> ((pNat Q /\ pNat D) /\ (pNat N /\ pr J x e. Z)) /\ (Q = D \/ obl_clear Q (pMul u8 N) D (pMul u8 N)) -> "
				#"obl_any L F x y /\ mem_raw_storeRel U (pAdd D (pMul u8 J)) u8 y U2 -> cgc_sweep U2 L A F Q D Z (ms J)")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (nats (λ (d . path) (apply g (append (list d 'anl 'anr 'anl) path)))) (nat-n (λ (d) (nats d 'anr 'anl))) (at-j (λ (d) (nats d 'anr 'anr)))
					(fills (λ (d) (g d 'anl 'anl 'anr))) (sweep (λ (d) (g d 'anl 'anl 'anl))) (store (λ (d) (g d 'anr 'anr)))
					(below-j (λ (d) `(Lsyl cgs_belowOf (iand ,(fills d) ,(at-j d)))))
					# the fact on `i` is the 1st after the premises
					(below-i (λ (d) `(Lsyl cgs_belowOf (iand ,(fills d) ,(fst (at d 1))))))
					(both (λ (d) `(iand (Lsyl indNatCv (Lsyl anl ,(below-i d))) (Lsyl indNatCv (Lsyl anl ,(below-j d))))))
					(near-at (λ (d) `(iand (iand ,(below-i d) ,(below-j d)) ,(nats d 'anl))))
					(place (λ (d below nat) `(Lsyl anl (Lsyl cgs_slotNat (iand ,below (iand ,nat ,(nat-n d)))))))
					(new-place (λ (d) (place d (below-j d) (nats d 'anl 'anr))))
					(keep (λ (d nat clear p) (mps '(!! cgs_exKeep p) `(iand (iand (iand ,(new-place d) ,(place d (below-i d) nat)) ,clear) ,(store d)) p)))
					(window (λ (d nat) `(iand ,nat (Lsyl anr (Lsyl cgs_slotNat (iand ,(below-j d) (iand ,nat ,(nat-n d)))))))))
				`(exp (exp (Lsyl (!! cgs_sweepMake i o p) (iand
					,(all '(i o) `(exp ,(keep 1 (nats 1 'anl 'anl)
						`(Lmpd ,(g 1 'anl 'anr 'anr) (eord
							(exp (Lsyl cgs_nextAfter_ (iand ,(near-at 2) (iand anr ,(snd (at 2 1))))))
							(exp ,(mps 'obl_clearIn `(iand ,(window 2 (nats 2 'anl 'anr)) ,(window 2 (nats 2 'anl 'anl)))
								`(Lsyl cgs_slotWithin (iand ,(below-j 2) (iand ,(nats 2 'anl 'anr) ,(nat-n 2)))) `(Lsyl cgs_slotWithin (iand ,(below-i 2) (iand ,(nats 2 'anl 'anl) ,(nat-n 2))))
								'(Lsyl obl_clearSym anr)))))
						(mps '(!! cgs_unsentAt i o p) (sweep 1) `(iand ,(fst (at 1 1)) (Lsyl cgs_nextSmall_ (iand ,(both 1) ,(snd (at 1 1)))))))))
					,(all '(i o) `(exp (casesd
						(exp ,(keep 2 (nats 2 'anl 'anr) `(Lsyl cgs_nextLess_ (iand ,(near-at 2) anr)) (mps '(!! cgs_sentAt i o p) (sweep 2) `(iand ,(fst (at 2 1)) anr))))
						(exp ,(let ((is `(Lsyl cgs_nextIs (iand ,(both 2) (iand ,(snd (at 2 1)) anr)))))
							(put-names '() `((p ,V)) (λ (lf eq) (lf '(and (obl_any L F o p) (cgc_word U2 (pAdd D (pMul (u8) i)) p)) `(iand
								(mpbird ,(congr 'congr_obl_any same same (mps 'cgs_sameContent (fills 2) `(sylc xElL (Lsyl xEq1 ,is) ,(fst (at 2 1))) (at-j 2)) same) ,(g 2 'anr 'anl))
								(mpbird ,(congr 'congr_cgc_word same `(Lsyl Taddeq2 (Lsyl Tmuleq2 ,is)) same) ,(mps 'mem_raw_storeLoad (new-place 2) (store 2))))))))))))))))))))
