# 1 object and 1 word: what they are, and a store elsewhere
(define-library (backend collector proof cells)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst any-set)
		(prefix (only (backend collector proof facts) F) backend/collector/proof/facts:)
		(prefix (only (logic nat peano ops summand) F) logic/nat/peano/ops/summand:))
	(export F eight)
	(begin
		(define F (unit "backend/collector/proof/cells"))
		(import-unit F backend/collector/proof/facts:F)
		(import-unit F logic/nat/peano/ops/summand:F)
		(define F (congr-lemmas F '((cgc_fills 2 #t))))
		(define eight `(La1i ,(bkM-nat 8)))

		# --A word with a content is an object's address or that of a block
		(define word-type (pS (num 0) (num 64)))
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define (other tag rest eq) `(sylc absurd (La1i (obl_pairNe ,(num 2) ,(num 0) ,(num tag) ,rest ,V ,V ,(ne 2 tag))) ,eq))
		(define (content tag rest) (snd `(xInjD ,any-set ,V ,any-set ,(pS (num tag) rest) anrl)))
		(define word (snd `(xInjD ,word-type ,V ,word-type ,V anrr)))
		(define bits `(mpbird ,(congr 'congr_yb_bits same word) (Lsyl anl anl)))
		(define entry `(sylc xElL (Lsyl xEq2 (opsSym ,word)) (Lsyl anr anl)))
		(theorem F cgs_anyE ((L A class) (x y set) (bound o s b set))
			#"obl_any L A x y -> yb_bits u40 y /\ (E. o (pr o y e. A /\ x = yo_ofObj o) \/ E. s E. b (pr (pr s b) y e. L /\ x = yo_ofCode s b))"
			`(eor (eor (eor (!! eex n (!! eex z ,(other 0 V 'anl))) (!! eex i (!! eex j (!! eex k ,(other 1 from-set 'anrl)))))
				(!! eex e (!! eex k (iand ,bits (orld ,(put-names '() `((o ,V)) (λ (lf eq)
					(lf '(and (wcel (pr o y) A) (= x (yo_ofObj o))) `(iand ,entry ,(content 1 V))))))))))
				(!! eex i (!! eex j (!! eex k (iand ,bits (orrd ,(put-names '() `((s ,V) (b ,V)) (λ (lf eq)
					(lf '(and (wcel (pr (pr s b) y) L) (= x (yo_ofCode s b))) `(iand ,entry ,(content 0 (pS V V)))))))))))))
		(theorem F cgs_anyObj ((L A class) (o x y set)) #"yb_bits u40 y /\ (pr o y e. A /\ x = yo_ofObj o) -> obl_any L A x y"
			`(mpbird ,(congr 'congr_obl_any same same 'anrr same) (Lsyl (obl_valObjI ,V ,V) (iand anl anrl))))
		(theorem F cgs_anyCode ((L A class) (s b x y set)) #"yb_bits u40 y /\ (pr (pr s b) y e. L /\ x = yo_ofCode s b) -> obl_any L A x y"
			`(mpbird ,(congr 'congr_obl_any same same 'anrr same) (Lsyl (obl_valOfCodeI ,V ,V ,V) (iand anl anrl))))
		(theorem F cgs_wordBits ((U Q X class)) #"cgc_word U Q X -> yb_bits u40 X"
			`(mpbid (La1i (ax_mp ,(bkM-mul 8 8) (Lsyl congr_yb_bits (iand Lid ,same)))) (Lsyl anl anr)))

		# --Objects of the store
		(theorem F cgs_objI ((I class) (v k r b s d set)) #"~ v = mz /\ pr v (yo_object k r b s d) e. I -> cgc_obj I v r b s d"
			(named `(iand anl (!! xPut c ,V (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) anlr)))))
		(theorem F cgs_soundAt ((I class) (bound o x k r b s d set))
			#"cgc_sound I -> pr o x e. I -> E. k E. r E. b E. s E. d (x = yo_object k r b s d /\ (cgc_fills s r /\ (o = mz \/ ~ (r = mz /\ b = mz))))"
			(named `(Lsyl ,(inst '(o x)) anr)))
		(theorem F cgs_objOf ((I class) (bound v e r b s d set)) #"cgc_sound I -> pr v e e. I /\ ~ v = mz -> E. r E. b E. s E. d cgc_obj I v r b s d"
			`(exp (Lmpd ,(mps '(!! cgs_soundAt v e k r1 b1 s1 d1) 'anl 'anrl) ,(elim '(k r1 b1 s1 d1)
				(put-names '() `((r ,V) (b ,V) (s ,V) (d ,V)) (λ (lf eq) (lf '(cgc_obj I v r b s d)
					'(Lsyl (! cgs_objI _ _ k _ _ _ _) (iand (Lsyl anrr anl) (sylc xElL (Lsyl xEq2 (Lsyl anl anr)) (Lsyl anrl anl)))))))))))
		(theorem F cgs_objSome ((I class) (bound v r b s d set)) #"cgc_sound I -> cgc_obj I v r b s d -> cgc_fills s r /\ ~ (r = mz /\ b = mz)"
			(let* ((eqs `(Lsyl obl_objInj (mEqTrd (opsSym ,(at 4 3)) ,(fst (at 4 4))))) (r (pth eqs 'anl 'anl)) (b (pth eqs 'anl 'anr)) (s (pth eqs 'anr 'anl)))
				`(exp (Lmpd (Lsyl anr (Lsyl (!! cgi_objHas k) anr)) ,(elim '(k)
					`(!! opsUse x (La1i ,(pS V V V V V)) (Lmpd ,(mps '(!! cgs_soundAt v x k1 r1 b1 s1 d1) (up 3) '(sylc xElL (Lsyl xEq2 (opsSym anr)) anlr))
						,(elim '(k1 r1 b1 s1 d1) `(iand
							(mpbird ,(congr 'congr_cgc_fills s r) ,(fst (snd (at 4 4))))
							(Lmpd ,(snd (snd (at 4 4))) (eord
								(exp (sylc absurd ,(fst `(Lsyl (!! cgi_objHas k) ,(at 5 1))) anr))
								(exp (mpbird (noteqd (aneqd (Lsyl Teqeq1 (Lsyl ,r anl)) (Lsyl Teqeq1 (Lsyl ,b anl)))) anr)))))))))))))

		# --Where the word below octet 0 and the 2 parts of an object are in its tile
		(theorem F cgs_region_ ((V R B Q N H class)) #"obl_region V R B Q N /\ (pNat H /\ pAdd H u8 = V) -> (pNat H /\ pNat u8) /\ (~ paLT H Q /\ ~ paLT (pAdd Q N) (pAdd H u8))" (proof (by lia :cert (#false (((0 1) (2 -1)) ((2 1) (1 -1)))))))
		(theorem F cgs_below ((V R B Q N H class)) #"cgc_tile V R B Q N /\ (pNat H /\ pAdd H u8 = V) -> obl_within H u8 Q N"
			(named `(Lmpd anl ,(elim '(c) '(Lsyl cgs_region_ (iand anrr (Lsyl anr anl)))))))
		(theorem F cgs_part_ ((V R B C U M Q N class)) #"(~ paLT C B /\ obl_region V R C Q N) /\ obl_region V R B U M -> (pNat U /\ pNat M) /\ (~ paLT U Q /\ ~ paLT (pAdd Q N) (pAdd U M))" (proof (by lia :cert (#false (((0 1) (2 -1)) ((3 1) (1 -1) (4 1)))))))
		(theorem F cgs_part ((V R B U M Q N class)) #"cgc_tile V R B Q N /\ obl_region V R B U M -> obl_within U M Q N"
			(named `(Lmpd anl ,(elim '(c) '(Lsyl cgs_part_ (iand (iand (Lsyl anl (Lsyl anr anrl)) anrr) (Lsyl anr anl)))))))
		(theorem F cgs_slots_ ((V R C Q N class)) #"obl_region V R C Q N /\ paLT mz R -> ~ paLT N u10" (proof (by lia :cert ((0 1) (1 -1) (2 8)))))
		(theorem F cgs_octets_ ((V R C K Q N class)) #"(obl_region V R C Q N /\ (pNat K /\ C = pMul u8 K)) /\ paLT mz K -> ~ paLT N u10" (proof (by lia :cert ((0 1) (1 -1) (2 -1) (3 8)))))
		(theorem F cgs_no ((R class)) #"pNat R /\ ~ paLT mz R -> R = mz"
			'(Lmpd (Lsyl cgi_order (iand anl (La1i pZeroNat))) (eord (exp anr) (eord (exp (sylc absurd (Lsyl ordZeroLeast anll) anr)) (exp (sylc absurd anlr anr))))))
		(theorem F cgs_noOctets_ ((B C K class)) #"(pNat B /\ (pNat K /\ C = pMul u8 K)) /\ (K = mz /\ ~ paLT C B) -> ~ paLT mz B" (proof (by lia :cert ((2 1) (0 1) (1 8)))))
		(theorem F cgs_big ((V R B Q N class)) #"(pNat B /\ cgc_tile V R B Q N) /\ ~ (R = mz /\ B = mz) -> ~ paLT N u10"
			(let* ((reg (λ (d) (snd (at d 1)))) (k (λ (d) (at d 2))))
				(named `(Lmpd anlr ,(elim '(c) `(Lmpd (Lsyl anl (Lsyl anl anr)) ,(elim '(k)
					`(casesd (exp (Lsyl cgs_slots_ (iand ,(reg 3) anr))) (exp (casesd (exp (Lsyl cgs_octets_ (iand (iand ,(reg 4) ,(k 4)) anr)))
						(exp (sylc absurd ,(pth (up 4) 'anr) (iand
							(Lsyl cgs_no (iand ,(pth (reg 4) 'anl 'anl 'anr) anlr))
							(Lsyl cgs_no (iand ,(pth (up 4) 'anl 'anl) (Lsyl cgs_noOctets_ (iand (iand ,(pth (up 4) 'anl 'anl) ,(k 4))
								(iand (Lsyl cgs_no (iand ,(fst (k 4)) anr)) ,(pth (at 4 1) 'anl 'anr 'anl)))))))))))))))))))

		# --A store of a word to a window that has nothing of the tile keeps the object in it
		(theorem F cgs_offTile ((V R B Q N A K class)) #"(cgc_tile V R B Q N /\ obl_clear Q N A K) /\ (pNat A /\ pNat K) -> obl_off V R B A K"
			(named (all '(u n) `(exp ,(mps 'obl_clearIn '(iand (Lsyl anr (Lsyl cgi_tileNat (Lsyl anl anll))) anlr) '(Lsyl cgs_part (iand (Lsyl anl anll) anr)) '(Lsyl obl_withinAll anlr) '(Lsyl anr anll))))))
		(define store (str #"(cgc_tile V R B Q N /\ obl_clear Q N A u8) /\ (pNat A /\ mem_raw_storeRel U A u8 X W)"))
		(theorem F cgs_bodyKeep ((V R B Q N A X U W L F S D class)) (str store " -> obl_body U L F V R B S D -> obl_body W L F V R B S D")
			`(exp ,(mps 'obl_bodyKeep 'anr `(iand (iand (Lsyl anl anlr) ,eight) (iand (Lsyl cgs_offTile (iand anll (iand (Lsyl anl anlr) ,eight))) (Lsyl anr anlr))))))
		(theorem F cgs_wordKeep ((U A X W Q Y class)) #"((pNat A /\ pNat Q) /\ obl_clear A u8 Q u8) /\ mem_raw_storeRel U A u8 X W -> cgc_word U Q Y -> cgc_word W Q Y"
			`(exp ,(mps 'abp_loadKeep (pth 'anl 'anl 'anl 'anl) (pth 'anl 'anl 'anl 'anr) (pth 'anl 'anl 'anr) 'anlr 'anr)))
		(theorem F cgs_headE ((U V H class) (bound q set)) #"cgc_headAt U V H -> E. q (pAdd q u8 = V /\ cgc_word U q H)" 'Lid)
		(theorem F cgs_headI ((U V H Q class)) #"pNat Q /\ (pAdd Q u8 = V /\ cgc_word U Q H) -> cgc_headAt U V H"
			(let ((eq '(mEqTrd anr (Lsyl anr anlr))))
				(named `(!! opsUseNat a anl (!! xPut q ,V (iand
					(mEqTrd (Lsyl Taddeq1 ,eq) (Lsyl anl (Lsyl anr anll))) (mpbird ,(congr 'congr_cgc_word same eq same) (Lsyl anr (Lsyl anr anll)))))))))
		(theorem F cgs_clearIn ((H Q N A class)) #"(obl_within H u8 Q N /\ obl_clear Q N A u8) /\ (pNat A /\ (pNat Q /\ pNat N)) -> obl_clear A u8 H u8"
			`(Lsyl obl_clearSym ,(mps 'obl_clearIn `(iand anrr (iand anrl ,eight)) 'anll `(Lsyl obl_withinAll (iand anrl ,eight)) 'anlr)))
		(theorem F cgs_above_ ((V R C Q N class)) #"obl_region V R C Q N -> ~ V = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F cgs_addNat ((V R B Q N H class)) #"cgc_tile V R B Q N /\ pAdd H u8 = V -> pNat H"
			(named `(Lmpd anl ,(elim '(c) (mps 'pAddNatL '(mpbird (noteqd (Lsyl Teqeq1 anlr)) (Lsyl cgs_above_ anrr)) eight '(mpbird (Lsyl bNatCong anlr) (Lsyl anl (Lsyl anl (Lsyl anl anrr)))))))))
		(theorem F cgs_headKeep ((V R B Q N A X U W H class)) (str store " -> cgc_headAt U V H -> cgc_headAt W V H")
			`(exp (Lmpd (Lsyl (!! cgs_headE q) anr) ,(elim '(q)
				(let ((q-nat `(Lsyl cgs_addNat (iand ,(pth (up 2) 'anl 'anl) anrl))))
					`(Lsyl cgs_headI (iand ,q-nat (iand anrl ,(mps 'cgs_wordKeep
						`(iand (iand (iand ,(pth (up 2) 'anr 'anl) ,q-nat) (Lsyl cgs_clearIn (iand
							(iand (Lsyl cgs_below (iand ,(pth (up 2) 'anl 'anl) (iand ,q-nat anrl))) ,(pth (up 2) 'anl 'anr))
							(iand ,(pth (up 2) 'anr 'anl) ,(pth (up 2) 'anl 'anl 'cgi_tileNat 'anr)))))
							,(pth (up 2) 'anr 'anr))
						'anrr)))))))))))
