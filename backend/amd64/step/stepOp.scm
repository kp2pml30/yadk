(define-library (backend amd64 step stepOp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 block ltBits) F) backend/amd64/block/ltBits:)
		(prefix (only (backend amd64 step flow) F) backend/amd64/step/flow:)
		(prefix (only (backend amd64 step enter) F) backend/amd64/step/enter:)
		(prefix (only (backend amd64 step exec) F) backend/amd64/step/exec:)
		(prefix (only (backend amd64 step heap) F) backend/amd64/step/heap:)
		(prefix (only (backend amd64 step stepK) F) backend/amd64/step/stepK:)
		(prefix (only (backend amd64 step stepMem) F) backend/amd64/step/stepMem:)
		(prefix (only (backend amd64 block stepOp) F) backend/amd64/block/stepOp:)
		(only (logic zf logic) foldl)
		(only (model yair irSem) sem-app)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-mul bkM-nat bkM-ne bkM-suc)
		(only (backend amd64 block bkLcong) bkLc-cong)
		(prefix (only (backend amd64 step stepK) bkLc-tab) stepK:)
		(only (backend amd64 step flow) old-tag)
		(only (backend amd64 block dcell) sApp sElim sExps)
		(only (backend amd64 block encM) bkMp)
		(only (backend amd64 block flow) sElimC)
		(only (backend amd64 block image) iOr)
		(only (backend amd64 block sNode) bkA bkE bkS_nApp)
		(only (backend amd64 block stepMem) bkP2-cat bkP2-ex bkP2-or)
		(only (backend amd64 block stepOp) bkP3-nd9 bkU-h bkU-up bkU-ph bkU-ph%m bkU-keepA bkU-cg))
	(export F bkP3-phI bkP3-next bkP3-plus bkP3-ar bkP3-AR bkP3-MB bkP3-MB%m bkP3-NB bkP3-NB%m bkP3-IB bkP3-SZ bkP3-LE bkP3-WA bkP3-WI bkP3-NN bkP3-ST bkU-args bkU-sz bkU-lt bkU-xw bkU-nx bkU-nx%m bkU-exec bkU-exec%m bkU-load bkU-move bkU-shift bkU-sub)
	(begin
		(define F (unit "backend/amd64/step/stepOp"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/block/ltBits:F)
		(import-unit F backend/amd64/step/flow:F)
		(import-unit F backend/amd64/step/enter:F)
		(import-unit F backend/amd64/step/exec:F)
		(import-unit F backend/amd64/step/heap:F)
		(import-unit F backend/amd64/step/stepK:F)
		(import-unit F backend/amd64/step/stepMem:F)
		(import-unit F backend/amd64/block/stepOp:F)
		(define bkLc-tab stepK:bkLc-tab)
		(theorem F p4cP3_bsLe ((L D class) (r set))
			#"p4c_src L D -> word_below (bk_nb L) r -> word_le (p4c_bs L r) (p4c_total L)"
			(with-dummies (aux1)
				(list 'exp
					(list 'sylc 'bkP3_leW '(La1i p4cL_bsNat)
						(list 'sylc 'p4cL_k0Le '(La1i bkS_sumNat)
							(sApp 'bkP3_sumLe '(Lsyl indNatCv (Lsyl anl anr)) '(La1i bkL_lenNat) '(La1i p4cL_bszH)
								'(orld (Lsyl anr anr))))))))
		(theorem F p4cP3_ca0Lt ((L D class)) #"p4c_ok L D -> paLT (p4c_ca L mz) u80000000"
			(let* ((nca '(sylc p4c_caNat anl (La1i pZeroNat))))
				(list 'bkS_Tsyl3 'ordTrans nca
					(list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Dadd02 nca))
						(list 'bkS_Tsyl3 'wrW_ltAddL '(La1i pZeroNat) nca (list 'La1i (bkM-lt 0 8))))
					(list 'bkS_Tsyl3 'p4c_caLt 'p4c_okLayout '(La1i pZeroNat)
						(list 'La1i (bkMp 'wrW_ltAddR 'pZeroNat '(ax_mp bkL_lenNat bkMe_mulNat) (bkM-lt 0 64)))))))
		(theorem F p4cP3_addrW ((L D K class))
			#"p4c_ok L D -> pNat K -> word_le K (p4c_total L) -> pNat (bk_addr K) /\ paLT (bk_addr K) u80000000"
			(let*
				((nA '(Lsyl bk_addrNat anlr))
					(CA '(opsSym (mEqTrd (Taddeq2d (Dmul02 (La1i tu8))) (Dadd02 (La1i p4cL_caBase))))))
				(sExps 3
					(list 'iand nA
						(list 'bkS_Tsyl3 'bkL_leLt nA '(sylc bkP3_addrLe anlr anr)
							(list 'mpbird (list 'Lsyl 'word_ltCongL CA) '(Lsyl p4cP3_ca0Lt anll)))))))
		# A table address is a word
		(theorem F p4cP3_taW ((L D class) (bound r set))
			#"p4c_ok L D -> word_below (bk_nt (p4_old D)) r -> x_word (p4c_ta L D r)"
			(mm1-proof
				(let*
					((nN '(La1i pTheNat)) (nr '(Lsyl indNatCv (Lsyl anl anr))) (nt '(La1i bkL_lenNat))
						(nfs '(La1i tu40)))
					(let* ((nrN (list 'sylc 'pMulNat nr nN)) (U (lambda (p) (list 'Lsyl p 'anl))))
						(let*
							((LT (sApp 'bkS_fcellLt (U nN) (U '(Lsyl anl anr)) (U '(Lsyl anr anr)) '(La1i pZeroNat) 'anr)))
							(let*
								((CL (sApp 'wrW_ltAddL (U nrN) (U nfs) (list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Dadd02 (U nrN))) LT))))
								(let* ((CW (sApp 'p4cK_caLt '(Lsyl anl anl) (list 'sylc 'pAddNat (U nfs) (U nrN)) CL)) (E (list 'Lsyl 'Taddeq2 (list 'mEqTrd (list 'Tmuleq2d '(opsSym anr)) (list 'mEqTrd (list 'Dmul02 (U nr)) (list 'opsSym (list 'mEqTrd (list 'Tmuleq2d '(opsSym anr)) (list 'Dmul02 (U nt))))))))) (let* ((nC (list 'sylc 'pAddNat (U nfs) (list 'sylc 'pMulNat (U nt) (U nN))))) (with-dummies (aux1 aux2 aux3) (list 'exp (list 'Lmpd (list 'Lsyl 'bkS_TzeroLe nN) (list 'eord (list 'exp (list 'mpbird (list 'Lsyl 'bkK_wordC (list 'Lsyl 'p4cLc_k_ca_1 E)) (list 'sylc 'bkK_31w (list 'sylc 'p4c_caNat '(Lsyl anl (Lsyl anl anl)) nC) '(Lsyl anr (Lsyl p4c_okLayout (Lsyl anl anl)))))) (list 'exp (list 'sylc 'bkK_31w (list 'Lsyl 'anl CW) (list 'Lsyl 'anr CW)))))))))))))))
		# The machine value of a constant, `addr` or handle node is a word
		(theorem F p4cP3_immW ((L D J M T V class) (bound f a set))
			#"p4c_ok L D -> p4cS_fokC L D J M T f a \/ p4cS_fnewC L D J M T f a -> p4c_immV L D f V -> x_word V"
			(mm1-proof
				(let*
					((fok (lambda (up tag hf)
								`(Lmpd (Lsyl ,(bkA 3 2) ,up) (eord (La1i Lid) (exp (sylc absurd (Lsyl (Lsyl ,(old-tag tag) ,hf) anl) (Lsyl p4cS_fnewK anr)))))))
						(CM
							(sElim '(h)
								`(Lmpd (Lsyl ,(bkA 3 2) anl)
									(eord (exp (sylc absurd (Lsyl p4cS_fokK anr) (Lsyl orl (Lsyl (!! iex h) (Lsyl anl anlr)))))
										(exp (Lmpd (Lsyl anr (sylc (!! p4cS_fnewM r) (Lsyl anl anlr) anr))
											,(sElim '(r)
												`(mpbird (Lsyl bkK_wordC (mEqTrd (Lsyl anr (Lsyl anlr anl)) (Lsyl p4cL_haCong (bkS_Tsyl3 p4cH_hix (Lsyl p4cL_srcHeaps (Lsyl anl (Lsyl ,(bkA 3 1) (Lsyl anl anll)))) anrl anrr))))
													(sylc p4cH_haWord (Lsyl ,(bkA 3 1) (Lsyl anl anll)) anrl)))))))))
						(K
							(lambda (sel tag wW imm)
								(list 'exp (list 'Lmpd (sApp sel 'anr (fok 'anll imm 'anr)) (sElim '(l2) (list 'mpbird (list 'Lsyl 'bkK_wordC (list 'sylc (list 'bkS_fhdEq tag 'ir_setIsSet 'ir_setIsSet) '(Lsyl anr anl) '(Lsyl anll anr))) (list 'Lsyl wW '(Lsyl anr anr)))))))))
					(let*
						((C1
								(sElim '(l) (list 'mpbird '(Lsyl bkK_wordC (Lsyl anr anr)) (list 'Lmpd '(Lsyl anl anr) (list 'eord (K 'p4cS_fokS1 'ir_czIsSet 'bkP3_w1W 'ir_fConst1) (K 'p4cS_fokS64 'ir_catS1 'bkP3_w64W 'ir_fConst64))))))
							(G (lambda (k) (list 'Lsyl (bkA 3 k) '(Lsyl anl anll))))
							(FX '(Lsyl anl (Lsyl anr anll))) (VX '(Lsyl anr (Lsyl anr anll)))
							(FX2 '(Lsyl anl anlr)) (WB '(Lsyl anl anr)))
						(let*
							((INJ (lambda (tag) (list 'Lsyl 'ir_pairInj (list 'sylc (list 'bkS_fhdEq tag 'ir_catPS 'ir_catPS) FX FX2))))
								(SRC (list 'Lsyl 'anl (G 1))))
							(let*
								((VV (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl (INJ 'ir_catS8)))) (HH (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl 'anl (INJ 'ir_catS10)))) (PARTS '(Lsyl bkS_fblockParts (Lsyl anr anr))))
								(let* ((BLK (sApp 'p4cS_jBlkEq SRC WB (list 'mEqTrd (list 'Lsyl 'anl PARTS) (list 'opsSym VV)))) (AW (sApp 'p4cP3_addrW (G 1) '(La1i p4cL_bsNat) (sApp 'p4cP3_bsLe SRC WB))) (TIX (sApp 'p4cS_ftix SRC WB (list 'mEqTrd '(Lsyl anrl anr) (list 'opsSym HH))))) (let* ((CA (sElim '(v s) (list 'Lmpd (sApp 'p4cS_fokSAddr '(Lsyl anl anr) (fok 'anl 'ir_fAddr '(Lsyl anl anr))) (sElimC '(v2 s2) '(j b) (list 'mpbird (list 'Lsyl 'bkK_wordC (list 'mEqTrd VX (list 'Lsyl 'bkLc_k_bk_addr_0 (list 'Lsyl 'p4cLc_k_bs_1 BLK)))) (list 'sylc 'bkK_31w (list 'Lsyl 'anl AW) (list 'Lsyl 'anr AW))))))) (CT (sElim '(h e) (list 'Lmpd (sApp 'p4cS_fokSTab '(Lsyl anl anr) (fok 'anl 'ir_fTable '(Lsyl anl anr))) (sElimC '(h2 e2) '(r) (list 'mpbird (list 'Lsyl 'bkK_wordC (list 'mEqTrd VX (list 'Lsyl 'p4cLc_k_ta_2 TIX))) (sApp 'p4cP3_taW (G 1) WB))))))) (refine (bkE 3 (list 'Lmpd (bkA 3 3) (list 'eord (list 'eord (list 'eord C1 CA) CT) CM))))))))))))
		# `p4c_phImm`, `p4c_phBin` follow their node position, and give the slot's phase
		(theorem F p4cP3_k_phImm_3 ((L D M T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phImm L D c0 Xc M T Q r m <-> p4c_phImm L D c0 Yc M T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phImm 3))))
		(theorem F p4cP3_k_phImm_4 ((L D J T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phImm L D c0 J Xc T Q r m <-> p4c_phImm L D c0 J Yc T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phImm 4))))
		(theorem F p4cP3_k_phImm_5 ((L D J M Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phImm L D c0 J M Xc Q r m <-> p4c_phImm L D c0 J M Yc Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phImm 5))))
		(theorem F p4cP3_k_phImm_6 ((L D J M T class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phImm L D c0 J M T Xc r m <-> p4c_phImm L D c0 J M T Yc r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'p4c_phImm 6))))
		(theorem F p4cP3_k_phBin_3 ((L D M T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phBin L D c0 Xc M T Q r m <-> p4c_phBin L D c0 Yc M T Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_phBin 3))))
		(theorem F p4cP3_k_phBin_4 ((L D J T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phBin L D c0 J Xc T Q r m <-> p4c_phBin L D c0 J Yc T Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_phBin 4))))
		(theorem F p4cP3_k_phBin_5 ((L D J M Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phBin L D c0 J M Xc Q r m <-> p4c_phBin L D c0 J M Yc Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_phBin 5))))
		(theorem F p4cP3_k_phBin_6 ((L D J M T class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (p4c_phBin L D c0 J M T Xc r m <-> p4c_phBin L D c0 J M T Yc r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_phBin 6))))
		# `(bkP3-phI k3 k4 k5 k6 inj)`: proof of `p4cK_phMemI` for the phase kind with congruences `k3..k6`, injected by `inj`
		(define (bkP3-phI k3 k4 k5 k6 inj)
			(mm1-lazy
				(let*
					((e (lambda (p) (list 'Lsyl '(bi2i mSetEq) p))) (s (lambda (p) p)) (hq 'anl)
						(ht '(Lsyl anl anr)) (hm '(Lsyl anl (Lsyl anr anr)))
						(hj '(Lsyl anl (Lsyl anr (Lsyl anr anr)))) (G '(Lsyl anr (Lsyl anr (Lsyl anr anr)))))
					(let*
						((IDX
								(list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_1 (e hj)) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_2 (e hm)) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_3 (e ht)) (list 'Lsyl 'p4cLc_k_idx_4 (e hq))))))
							(RNG
								(list 'aneqd (list 'aneqd (list 'Lsyl 'xBelowIdx (s hj)) (list 'bitrd (list 'Lsyl 'xBelowBound (list 'Lsyl 'Tsuceq (list 'Lsyl 'bkLc_k_bk_n_1 (e hj)))) (list 'Lsyl 'xBelowIdx (s hm)))) (list 'aneqd (list 'bitrd (list 'Lsyl 'xBelowBound (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_gl_1 (e hj)) (list 'Lsyl 'bkLc_k_bk_gl_2 (e hm)))) (list 'Lsyl 'xBelowIdx (s ht))) (list 'bitrd (list 'Lsyl 'xBelowBound (list 'mEqTrd (list 'Lsyl 'p4cLc_k_size_1 (e hj)) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_size_2 (e hm)) (list 'Lsyl 'p4cLc_k_size_3 (e ht))))) (list 'Lsyl 'xBelowIdx (s hq))))))
							(PM
								(list 'bitrd (list 'Lsyl k3 (e hj)) (list 'bitrd (list 'Lsyl k4 (e hm)) (list 'bitrd (list 'Lsyl k5 (e ht)) (list 'Lsyl k6 (e hq)))))))
						(tac-bind
							(tac-bind (mm1-call inj (list 'mpbird PM (list 'Lsyl 'anr G)))
								(lambda (%v1) (tac-return (list 'iand (list 'iand (list 'mEqTrd (list 'Lsyl 'anll G) (list 'opsSym IDX)) (list 'mpbird RNG (list 'Lsyl 'anlr G))) %v1))))
							(lambda (BODY)
								(refine (bkE 3 (list '!! 'put 'j1 (list 'exp (list '!! 'put 'M1 (list 'exp (list '!! 'put 'T1 (list 'exp (list '!! 'put 'q1 (list 'exp BODY))))))))))))))))
		(theorem F p4cP3_phImmI ((L D class) (c0 r m j M T q set) (K class))
			#"K = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phImm L D c0 j M T q r m -> p4c_ph L D c0 K r m"
			(mm1-proof
				(bkP3-phI 'p4cP3_k_phImm_3 'p4cP3_k_phImm_4 'p4cP3_k_phImm_5 'p4cP3_k_phImm_6
					(lambda (p) (bkP2-or '(orl orl orl) p)))))
		(theorem F p4cP3_phBinI ((L D class) (c0 r m j M T q set) (K class))
			#"K = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phBin L D c0 j M T q r m -> p4c_ph L D c0 K r m"
			(mm1-proof
				(bkP3-phI 'p4cP3_k_phBin_3 'p4cP3_k_phBin_4 'p4cP3_k_phBin_5 'p4cP3_k_phBin_6
					(lambda (p) (bkP2-or '(orl orl orr orl) p)))))
		# `p4cP2_next` / `p4cP2_plus` for the phase kind with intro `phI` and phase congruence `k6`
		(define (bkP3-next phI k6)
			(mm1-lazy
				(let* ((h (lambda (n) (list 'Lsyl (bkA 9 n) 'anl))) (qe 'anrr))
					(let* ((nq (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (h 6))))
						(let*
							((IP (bkS_nApp 'p4c_idxPlus (list (h 1) (list 'Lsyl 'anl (h 3)) (list 'Lsyl 'anr (h 3)) (h 4) nq '(La1i tu1)))))
							(let*
								((KE (list 'mEqTrd (list 'opsSym (list 'bkS_nadd1 (list 'mpbird (list 'Lsyl 'bNatCong (h 2)) '(La1i (bkS_TaddNat p4cL_bsNat))))) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 2)) (list 'mEqTrd (list 'opsSym IP) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_4 (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 5)) (h 7))) (list 'Lsyl 'p4cLc_k_idx_4 (list 'opsSym qe))))))))
								(refine (bkE 9 (list '!! 'opsUseNat 'q2 (list 'mpbid (list 'Lsyl 'bNatCong (bkA 9 7)) (list 'sylc 'pAddNat (bkA 9 6) '(La1i tu1))) (bkS_nApp phI (list KE (list 'iand (h 3) (list 'iand (h 4) (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL qe) (h 8))))) (list 'mpbird (list 'Lsyl k6 qe) (h 9)))))))))))))
		(define (bkP3-plus phI k6)
			(mm1-lazy
				(let* ((h (lambda (n) (list 'Lsyl (bkA 9 n) 'anl))) (qe 'anrr))
					(let* ((nq (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (h 6))))
						(let*
							((IP (bkS_nApp 'p4c_idxPlus (list (h 1) (list 'Lsyl 'anl (h 3)) (list 'Lsyl 'anr (h 3)) (h 4) nq (h 7)))))
							(let*
								((KE (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 2)) (list 'mEqTrd (list 'opsSym IP) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_4 (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 5)) (h 8))) (list 'Lsyl 'p4cLc_k_idx_4 (list 'opsSym qe)))))) (WQ (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL qe) (h 9)))))
								(let* ((IL (bkS_nApp 'p4c_idxLt (list (h 1) (list 'Lsyl 'anl (h 3)) (list 'Lsyl 'anr (h 3)) (h 4) WQ)))) (refine (bkE 9 (list '!! 'opsUseNat 'q2 (list 'mpbid (list 'Lsyl 'bNatCong (bkA 9 8)) (list 'sylc 'pAddNat (bkA 9 6) (bkA 9 7))) (list 'iand (list 'mpbird (list 'Lsyl 'word_ltCongL KE) (list 'Lsyl 'anr IL)) (list 'exp (bkS_nApp phI (list (list 'Lsyl KE 'anl) (list 'Lsyl (list 'iand (h 3) (list 'iand (h 4) WQ)) 'anl) (list 'mpbird (list 'Lsyl k6 (list 'Lsyl qe 'anl)) 'anr)))))))))))))))
		# The next phase `C + 1` of the node is the phase of the next slot
		(theorem F p4cP3_nextI ((L D class) (c0 r m k j M T q set) (C C1 class))
			#"p4c_src L D -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (p4c_size L j M T) -> p4c_phImm L D c0 j M T C1 r m -> p4c_ph L D c0 (ms k) r m"
			(mm1-proof (bkP3-next 'p4cP3_phImmI 'p4cP3_k_phImm_6)))
		(theorem F p4cP3_nextB ((L D class) (c0 r m k j M T q set) (C C1 class))
			#"p4c_src L D -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (p4c_size L j M T) -> p4c_phBin L D c0 j M T C1 r m -> p4c_ph L D c0 (ms k) r m"
			(mm1-proof (bkP3-next 'p4cP3_phBinI 'p4cP3_k_phBin_6)))
		# The phase `C + N` of the node is that of the slot `N` later
		(theorem F p4cP3_plusB ((L D class) (c0 r m k j M T q set) (C N C1 class))
			#"p4c_src L D -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pNat N -> pAdd C N = C1 -> paLT C1 (p4c_size L j M T) -> paLT (pAdd k N) (p4c_total L) /\ (p4c_phBin L D c0 j M T C1 r m -> p4c_ph L D c0 (pAdd k N) r m)"
			(mm1-proof (bkP3-plus 'p4cP3_phBinI 'p4cP3_k_phBin_6)))
		(theorem F p4cU_cJ ((L D M T Q class) (c0 r m set) (X Y class))
			#"X = Y -> (p4c_phLt L D c0 X M T Q r m <-> p4c_phLt L D c0 Y M T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_phLt 3))))
		(theorem F p4cU_cM ((L D J T Q class) (c0 r m set) (X Y class))
			#"X = Y -> (p4c_phLt L D c0 J X T Q r m <-> p4c_phLt L D c0 J Y T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_phLt 4))))
		(theorem F p4cU_cT ((L D J M Q class) (c0 r m set) (X Y class))
			#"X = Y -> (p4c_phLt L D c0 J M X Q r m <-> p4c_phLt L D c0 J M Y Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_phLt 5))))
		(theorem F p4cU_cQ ((L D J M T class) (c0 r m set) (X Y class))
			#"X = Y -> (p4c_phLt L D c0 J M T X r m <-> p4c_phLt L D c0 J M T Y r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkLc-cong bkLc-tab 'p4c_phLt 6))))
		(theorem F p4cU_phI ((L D class) (c0 r m j M T q set) (K class))
			#"K = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phLt L D c0 j M T q r m -> p4c_ph L D c0 K r m"
			(mm1-proof (bkP3-phI 'p4cU_cJ 'p4cU_cM 'p4cU_cT 'p4cU_cQ (lambda (p) (bkP2-or '(orl orl orr orr) p)))))
		(theorem F p4cU_next ((L D class) (c0 r m k j M T q set) (C C1 class))
			#"p4c_src L D -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (p4c_size L j M T) -> p4c_phLt L D c0 j M T C1 r m -> p4c_ph L D c0 (ms k) r m"
			(mm1-proof (bkP3-next 'p4cU_phI 'p4cU_cQ)))
		(theorem F p4cU_plus ((L D class) (c0 r m k j M T q set) (C N C1 class))
			#"p4c_src L D -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pNat N -> pAdd C N = C1 -> paLT C1 (p4c_size L j M T) -> paLT (pAdd k N) (p4c_total L) /\ (p4c_phLt L D c0 j M T C1 r m -> p4c_ph L D c0 (pAdd k N) r m)"
			(mm1-proof (bkP3-plus 'p4cU_phI 'p4cU_cQ)))
		# The last phase `C` of a straight-line node ends it: the next slot is phase 0 of the next node
		(theorem F p4cP3_fin ((L D class) (c0 r m2 k j M T q g2 w2 s2 set) (C class))
			#"p4c_ok L D -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = p4c_size L j M T -> bk_isOp (bk_node L j M T) \/ bk_isEff (bk_node L j M T) -> p4c_here L D c0 j (bk_fwM M T) (bk_fwT T) g2 w2 s2 m2 -> p4c_ph L D c0 (ms k) r m2"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 9 n))))
					(let*
						((src (list 'Lsyl 'anl (h 1))) (wj (list 'Lsyl 'anl (h 3)))
							(wM (list 'Lsyl 'anr (h 3))))
						(let*
							((NX (bkS_nApp 'p4c_idxNext (list src wj wM (h 4) (h 8))))
								(nq (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (h 6))))
							(let* ((IP (bkS_nApp 'p4c_idxPlus (list src wj wM (h 4) nq '(La1i tu1)))))
								(let* ((KE (list 'mEqTrd (list 'opsSym (list 'bkS_nadd1 (list 'mpbird (list 'Lsyl 'bNatCong (h 2)) '(La1i (bkS_TaddNat p4cL_bsNat))))) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 2)) (list 'mEqTrd (list 'opsSym IP) (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_4 (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 5)) (h 7))) (list 'Lsyl 'anl NX))))))) (let* ((PH (bkS_nApp 'p4c_enterPh (list (h 1) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wj)) (list 'Lsyl 'anr wj) (list 'Lsyl 'anll (list 'Lsyl 'anr NX)) (list 'Lsyl 'anlr (list 'Lsyl 'anr NX)) (list 'Lsyl 'anrl (list 'Lsyl 'anr NX)) (list 'Lsyl 'anrr (list 'Lsyl 'anr NX)) (h 9))))) (refine (bkE 9 (list 'mpbird (list 'Lsyl 'p4cK_phC KE) PH)))))))))))
		# Constants, `addr`, handles: the slots, a phase from its parts
		(define (mem-slot e side)
			`(Lsyl orr (Lsyl orl (Lsyl (!! iex f) (Lsyl (!! iex a) (Lsyl (!! iex k) (iand (Lsyl anll anl) (Lsyl orl (Lsyl orl (Lsyl (!! iex h) (iand (Lsyl anl anr) (Lsyl ,side ,e))))))))))))
		(theorem F p4cP3_insI0 ((L D J M T Q V class) (bound f a k set))
			#"bk_node L J M T = ir_op f a k -> p4c_immV L D f V -> Q = mz -> p4c_ins L D J M T Q (bk_eMovI x_rax V)"
			(mm1-proof
				(let*
					((OP
							(lambda (p)
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand '(Lsyl anll anl) p)))))))))))
						(B
							'(iand (Lsyl anl anr)
								(iand (Lsyl anr anl) (Lsyl bkLc_k_bk_eMovI_1 (Lsyl anr anr))))))
					(let*
						((CC
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex l) B))))))
							(CA
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'Lsyl '(!! iex v) (list 'Lsyl '(!! iex s) B)))))))
							(CT
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'Lsyl '(!! iex h) (list 'Lsyl '(!! iex e) B)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29)
							(bkE 3
								(list 'Lmpd (bkA 3 2) (list 'eord (list 'eord (list 'eord (sElim '(l) (OP CC)) (sElim '(v s) (OP CA))) (sElim '(h e) (OP CT))) (sElim '(h) (mem-slot '(iand (Lsyl anr anl) (Lsyl bkLc_k_bk_eMovI_1 (Lsyl anr anr))) 'orl))))))))))
		(theorem F p4cP3_insI1 ((L D J M T Q V class) (bound f a k set))
			#"bk_node L J M T = ir_op f a k -> p4c_immV L D f V -> Q = u1 -> p4c_ins L D J M T Q (bk_eSt x_rax (p4c_ca L (bk_en L J M T)))"
			(mm1-proof
				(let*
					((OP
							(lambda (x)
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand '(Lsyl anll anl) (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'iand x '(iand (Lsyl anr anl) (La1i mEqId)))))))))))))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29)
						(bkE 3
							(list 'Lmpd (bkA 3 2)
								(list 'eord (list 'eord (list 'eord (sElim '(l) (OP '(Lsyl orl (Lsyl (!! iex l) (Lsyl anl anr))))) (sElim '(v s) (OP '(Lsyl orr (Lsyl orl (Lsyl (!! iex v) (Lsyl (!! iex s) (Lsyl anl anr)))))))) (sElim '(h e) (OP '(Lsyl orr (Lsyl orr (Lsyl (!! iex h) (Lsyl (!! iex e) (Lsyl anl anr)))))))) (sElim '(h) (mem-slot '(iand (Lsyl anr anl) (La1i mEqId)) 'orr)))))))))
		(theorem F p4cP3_mkI ((L D class) (c0 set) (J M T Q class) (r m set) (bound f a k g w s v set))
			#"bk_node L J M T = ir_op f a k -> p4c_here L D c0 J M T g w s m -> p4c_immV L D f v /\ a = cz -> (Q = mz \/ (Q = u1 /\ x_reg r x_rax = v)) -> p4c_phImm L D c0 J M T Q r m"
			(bkE 4
				(list 'Lsyl '(!! iex f)
					(list 'Lsyl '(!! iex a)
						(list 'Lsyl '(!! iex k)
							(list 'Lsyl '(!! iex g) (list 'Lsyl '(!! iex w) (list 'Lsyl '(!! iex s) (list 'Lsyl '(!! iex v) (list 'iand (list 'iand (bkA 4 1) (bkA 4 2)) (list 'iand (bkA 4 3) (bkA 4 4))))))))))))
		# The phases. Hypotheses: 1 ok, 2 configuration, 3 state, 4 memory, 5 rip, 6 slot index, 7-8 position, 9 node shape,
		# 10 here, 11 the machine value, then the phase
		(theorem F p4cP3_i0 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 g w s v set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f a k1 -> p4c_here L D c0 j M T g w s m -> p4c_immV L D f v /\ a = cz -> q = mz -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((FE
								(bkS_nApp 'p4cS_fopC (list (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) (h 9))))
							(SZ
								(list 'mpbird (list 'Lsyl 'ordLtCongR (bkS_nApp 'p4c_sizeImm (list (h 9) (h 11)))) (list 'La1i (bkM-lt 1 2)))))
						(let*
							((PH (bkS_nApp 'p4cP3_mkI (list (U (h 9)) (U (h 10)) (U (h 11)) '(orrd (iand (La1i mEqId) (Lsyl anl anr)))))))
							(let*
								((NX (bkS_nApp 'p4cP3_nextI (list (U (list 'Lsyl 'anl (h 1))) (U (h 6)) (U (h 7)) (U (list 'Lsyl 'anl (h 8))) (U (h 12)) (list 'La1i (bkM-nat 0)) (list 'La1i (bkM-add 0 1)) (U SZ) PH))))
								(with-dummies (aux1) (bkE 12 (bkS_nApp 'p4cK_movI (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkS_nApp 'p4cP3_insI0 (list (h 9) (list 'Lsyl 'anl (h 11)) (h 12))) (h 4) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) (bkS_nApp 'p4cP3_immW (list (h 1) (list 'Lsyl 'anr FE) (list 'Lsyl 'anl (h 11)))) (list '!! 'iald 'r2 (list 'exp NX))))))))))))
		(theorem F p4cP3_i1 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 g w s v set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f a k1 -> p4c_here L D c0 j M T g w s m -> p4c_immV L D f v /\ a = cz -> q = u1 -> x_reg r x_rax = v -> p4c_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (n) (bkA 13 n))) (V (lambda (x) (list 'Lsyl x 'anl))) (ENN '(La1i bkS_enNat)))
					(let*
						((FE
								(bkS_nApp 'p4cS_fopC (list (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) (h 9))))
							(wj (list 'Lsyl 'anl (h 7))) (wM (list 'Lsyl 'anr (h 7)))
							(wT (list 'Lsyl 'anl (h 8))))
						(let*
							((CL (bkS_nApp 'p4cK_caLt (list (h 1) ENN (bkS_nApp 'wrW_ltAddR (list ENN '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) (list 'Lsyl 'anl FE))))))
								(SZE (list 'mEqTrd (list 'La1i (bkM-add 1 1)) (list 'opsSym (bkS_nApp 'p4c_sizeImm (list (h 9) (h 11)))))))
							(let* ((WR (list 'mpbid (list 'bkM_wrXD (V (h 13))) 'anr)))
								(let* ((ADV (bkS_nApp 'p4c_advImm (list (V (h 1)) (V wj) (V wM) (V wT) (V (h 10)) (V (h 9)) (V (list 'Lsyl 'anl (h 11))) WR))) (FIN (bkS_nApp 'p4cP3_fin (list (V (V (h 1))) (V (V (h 6))) (V (V (h 7))) (V (V wT)) (V (V (h 12))) (list 'La1i (bkM-nat 1)) (V (V SZE)) (V (V (list 'Lsyl 'orl (list 'Lsyl 'bkS_isOpI (h 9))))) 'anr)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (bkE 13 (bkS_nApp 'p4cK_st (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkS_nApp 'p4cP3_insI1 (list (h 9) (list 'Lsyl 'anl (h 11)) (h 12))) (h 4) (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))) (list 'Lsyl 'anl CL) (list 'Lsyl 'anr CL) (list 'Lsyl 'p4cP2_caNlt ENN) (list '!! 'iald 'm2 (list 'exp (list 'Lmpd ADV (sElim '(g2 s2) FIN)))))))))))))))
		# Steps of constants, `addr` and handles
		(theorem F p4c_stepImm ((L D class) (c0 w tr p r m t k j M T q set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phImm L D c0 j M T q r m -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((base (map (lambda (n) (list 'Lsyl (bkA 9 n) 'anl)) '(1 3 4 5 6 7 8 9))))
					(let*
						((A1
								(map (lambda (x) (list 'Lsyl x 'anl)) (bkP2-cat base '((Lsyl anll anr) (Lsyl anlr anr) (Lsyl anrl anr))))))
						(refine
							(bkE 9
								(bkP2-ex '(f a k1 g w9 s v) (list 'Lmpd '(Lsyl anrr anr) (list 'eord (list 'exp (bkS_nApp 'p4cP3_i0 (bkP2-cat A1 '(anr)))) (list 'exp (bkS_nApp 'p4cP3_i1 (bkP2-cat A1 '((Lsyl anl anr) (Lsyl anr anr))))))))))))))
		# `add`, `sub`, `eq`: the arguments are words in the frame, the slots, a phase from its parts
		(theorem F p4cP3_binA ((L D class) (J M T f x y k set))
			#"p4c_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_op f (ir_l2 x y) k -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64 \/ f = ir_fLtU64) -> paLT (bk_en L J M T) bk_fs /\ (p4c_arg L J M T x (ir_tWord ir_w64) /\ p4c_arg L J M T y (ir_tWord ir_w64))"
			(mm1-proof
				(let* ((g (lambda (n) (list 'Lsyl (bkA 6 n) 'anl))))
					(let*
						((ND9
								(list 'mEqTrd (g 5) '(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))
						(let* ((FE (sApp 'p4cS_fokO (g 1) (g 2) (g 3) (g 4) ND9
									(let ((o (lambda (t) `(exp (Lsyl ,(old-tag t) anr)))))
										`(Lmpd ,(g 6) (eord (eord (eord ,(o 'ir_fAdd64) ,(o 'ir_fSub64)) ,(o 'ir_fEq64)) ,(o 'ir_fLtU64)))))))
							(let*
								((S (lambda (th) (list 'exp (sApp th 'anr (list 'Lsyl (list 'Lsyl 'anr FE) 'anl))))))
								(let* ((K3 (list 'Lmpd (g 6) (list 'eord (list 'eord (list 'eord (S 'p4cS_fokSAdd) (S 'p4cS_fokSSub)) (S 'p4cS_fokSEq)) (S 'p4cU_fokSLt)))) (XY '(Lsyl ir_catL2E (mEqTrd (opsSym (Lsyl anl anr)) (Lsyl anr anl))))) (refine (bkE 6 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (list 'Lmpd (list 'Lsyl 'anr K3) (sElim '(x2 y2) (list 'iand (list 'Lsyl 'anl (list 'Lsyl FE 'anl)) (list 'iand (list 'mpbid (list 'Lsyl 'p4cS_fargCong (list 'Lsyl 'anl XY)) '(Lsyl anrl anr)) (list 'mpbid (list 'Lsyl 'p4cS_fargCong (list 'Lsyl 'anr XY)) '(Lsyl anrr anr)))))))))))))))))
		(theorem F p4cP3_insB ((L D J M T Q class) (bound f x y k set) (E (class x y)))
			#"bk_node L J M T = ir_op f (ir_l2 x y) k -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) /\ ((Q = mz /\ E = bk_eLd x_rax (p4c_xa L (bk_en L J M T) x)) \/ (Q = u1 /\ E = bk_eLd x_rcx (p4c_xa L (bk_en L J M T) y))) \/ f = ir_fAdd64 /\ (Q = u2 /\ E = bk_eAdd x_rcx x_rax) \/ f = ir_fSub64 /\ (Q = u2 /\ E = bk_eSub x_rcx x_rax) \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ (Q = Tb1 u1 /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T))) \/ f = ir_fEq64 /\ ((Q = u2 /\ E = bk_eSub x_rax x_rcx) \/ (Q = Tb1 u1 /\ E = bk_eMovI x_rax u1) \/ (Q = u4 /\ E = bk_eJrcxz (Tb0 (Tb1 u4))) \/ (Q = Tb1 u2 /\ E = bk_eMovI x_rax mz) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T)))) -> p4c_ins L D J M T Q E"
			(mm1-proof
				(let*
					((ND9
							'(mEqTrd (Lsyl anl anl)
								(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))
					(let* ((X8 '(Lsyl (bi2i mSetEq) anrl)) (Y8 '(Lsyl (bi2i mSetEq) anl)))
						(let*
							((XA (lambda (g z) (list 'aneq2d (list 'Lsyl 'Teqeq2 (list 'Lsyl 'bkLc_k_bk_eLd_1 (list 'Lsyl 'p4cLc_k_xa_2 z)))))))
							(let*
								((CONG (list 'oreqd (list 'oreqd (list 'oreqd (list 'oreqd (list 'aneq2d (list 'oreqd (XA 'x X8) (XA 'y Y8))) 'biidd) 'biidd) 'biidd) 'biidd)) (A9 (list 'mEqTrd '(Lsyl anr anrr) (list 'opsSym (list 'sylc 'ir_pairEq X8 (list 'sylc 'ir_pairEq Y8 '(La1i mEqId)))))))
								(let* ((BODY (list 'iand A9 (list 'orld (list 'mpbird CONG '(Lsyl anr (Lsyl anl anrr))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkE 2 (list 'Lmpd '(La1i ir_catL2S) (sElim '(a9) (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a9) (list 'Lsyl '(!! iex k) (list 'iand ND9 (list 'orrd (list '!! 'put 'x8 (list 'exp (list '!! 'put 'y8 (list 'exp BODY)))))))))))))))))))))))))
		(theorem F p4cP3_mkB ((L D class) (c0 set) (J M T Q class) (r m set) (bound f x y k g w s va vb set))
			#"bk_node L J M T = ir_op f (ir_l2 x y) k -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 J M T g w s m -> ir_look g x va -> ir_look g y vb -> (Q = mz \/ (Q = u1 /\ x_reg r x_rax = va) \/ (Q = u2 /\ (x_reg r x_rax = va /\ x_reg r x_rcx = vb)) \/ (Q = Tb1 u1 /\ (f = ir_fAdd64 /\ x_reg r x_rax = a64_wrap (pAdd va vb) \/ f = ir_fSub64 /\ (x_word (x_reg r x_rax) /\ a64_wrap (pAdd vb (x_reg r x_rax)) = va) \/ f = ir_fEq64 /\ (x_reg r x_rax = va /\ (x_word (x_reg r x_rcx) /\ a64_wrap (pAdd va (x_reg r x_rcx)) = vb)))) \/ (f = ir_fEq64 /\ ((Q = u4 /\ (x_reg r x_rax = u1 /\ (x_word (x_reg r x_rcx) /\ a64_wrap (pAdd va (x_reg r x_rcx)) = vb))) \/ (Q = Tb1 u2 /\ ~ va = vb) \/ (Q = Tb0 (Tb1 u1) /\ (va = vb /\ x_reg r x_rax = u1 \/ ~ va = vb /\ x_reg r x_rax = mz))))) -> p4c_phBin L D c0 J M T Q r m"
			(bkE 6
				(list 'Lsyl '(!! iex f)
					(list 'Lsyl '(!! iex x)
						(list 'Lsyl '(!! iex y)
							(list 'Lsyl '(!! iex k) (list 'Lsyl '(!! iex g) (list 'Lsyl '(!! iex w) (list 'Lsyl '(!! iex s) (list 'Lsyl '(!! iex va) (list 'Lsyl '(!! iex vb) (list 'iand (list 'iand (list 'iand (bkA 6 1) (bkA 6 2)) (bkA 6 3)) (list 'iand (list 'iand (bkA 6 4) (bkA 6 5)) (bkA 6 6))))))))))))))
		# A three-octet arithmetic slot (`p4cK_shr` pattern): `n` hypotheses before the final `A. r2`, `ex` the execution
		# lemma with its extra hypothesis indices `xs`, `(st h EX K)` the state after, `(ph EX Cr)` the next phase
		(define (bkP3-ar n ex xs st ph)
			(mm1-lazy
				(let* ((h (lambda (i) (bkA n i))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk))) (RW (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk (list 'La1i (bkM-nat 3)) (list 'La1i (bkM-lt 3 10)))))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))) (Cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp ex (bkP2-cat (list slot) (map (lambda (i) (K (h i))) xs) (list (K np) ins))))) (let* ((P2 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Lsyl 'Taddeq1 (K (h 4))))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (tac-bind (tac-bind (mm1-call st (lambda (p) (K p)) (list 'Lsyl 'anll (K (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P2) (list 'sylc 'bkK_31w (list 'Lsyl 'anl (K RW)) (list 'Lsyl 'anr (K RW)))) (list 'Lsyl 'anr (K (h 3))) EX) (lambda (%v2) (tac-return (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) %v2)))) (lambda (ST) (tac-bind (tac-bind (tac-bind (mm1-call ph EX Cr) (lambda (%v3) (tac-return (list 'mpbid (list 'Lsyl 'p4cK_phM MM) %v3)))) (lambda (%v4) (tac-return (list 'iand (list 'iand (list 'Lsyl 'anll EX) (list 'iand ST (list 'mpbid (list 'Lsyl 'p4cK_mM MM) (K (h 9))))) %v4)))) (lambda (F%) (let* ((T1 (list '!! 'alimd 'r2 (list 'exp (list '!! 'iald 'p2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%)))))))) (with-dummies (aux1 aux2) (bkE n (list 'exp (bkS_nApp 'p4cK_seq (list (list 'anwl (h 1)) (list 'anwl (h 2)) (list 'anwl (h 4)) (list 'anwl (h 5)) (list 'anwl (h 6)) (list 'anwl (h 7)) (list 'anwl (h 8)) (list 'anwl (h 9)) (list 'La1i (if (mm1-equal? ex 'p4c_exAdd) 'bk_nsAdd (if (mm1-equal? ex 'p4c_exMovR) 'bk_nsMovR 'bk_nsSub))) (list 'La1i (bkM-nat 3)) (list 'La1i (bkM-lt 3 10)) '(La1i (!! ax_gen i bk_padE3)) (list 'Lsyl 'alcom (list 'Lmpd 'anr (list 'anwl T1)))))))))))))))))))))))
		# `ADD H, G` and `SUB H, G` slots
		(theorem F p4cP3_slAdd ((L D class) (c0 tr p r m t k j M T q set) (G H class) (bound r2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q (bk_eAdd G H) -> p4c_mem L D m -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> x_word (a64_wrap (pAdd (x_reg r H) (x_reg r G))) -> A. r2 (a64_arith r r2 H (a64_wrap (pAdd (x_reg r H) (x_reg r G))) -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(bkP3-ar 14 'p4c_exAdd '(10 11 12 13)
					(mm1-efn
						(lambda (K sq w rg EX)
							(mm1-lazy
								(tac-bind (tac-bind (mm1-call K (bkA 14 14)) (lambda (%v5) (tac-return (list sq w rg %v5 (list 'Lsyl 'anr EX))))) (lambda (%v6) (tac-return (bkS_nApp 'bkK_stArith %v6)))))))
					(lambda (EX Cr) (list 'Lmpd (list 'Lsyl 'anr EX) Cr)))))
		(theorem F p4cU_slMove ((L D class) (c0 tr p r m t k j M T q set) (G H class) (bound r2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q (bk_eMovR G H) -> p4c_mem L D m -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> x_word (x_reg r G) -> A. r2 (x_movEffect r r2 H (x_reg r G) -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(bkP3-ar 14 'p4c_exMovR '(10 11 12 13)
					(mm1-efn
						(lambda (K sq w rg EX)
							(mm1-lazy
								(tac-bind (tac-bind (mm1-call K (bkA 14 14)) (lambda (%v7) (tac-return (list sq w rg %v7 (list 'Lsyl 'anr EX))))) (lambda (%v8) (tac-return (bkS_nApp 'bkK_stMov %v8)))))))
					(lambda (EX Cr) (list 'Lmpd (list 'Lsyl 'anr EX) Cr)))))
		(theorem F p4cP3_slSub ((L D class) (c0 tr p r m t k j M T q set) (G H class) (bound r2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q (bk_eSub G H) -> p4c_mem L D m -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> A. r2 ((a64_arith r r2 H (x_reg r2 H) /\ (x_word (x_reg r2 H) /\ a64_wrap (pAdd (x_reg r G) (x_reg r2 H)) = a64_wrap (x_reg r H))) -> p4c_ph L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(bkP3-ar 13 'p4c_exSub '(10 11 12 13)
					(lambda (K sq w rg EX)
						(bkS_nApp 'bkK_stArith
							(list sq w rg (list 'Lsyl 'anl (list 'Lsyl 'anr (list 'Lsyl 'anr EX)))
								(list 'Lsyl 'anl (list 'Lsyl 'anr EX)))))
					(lambda (EX Cr) (list 'Lmpd (list 'Lsyl 'anr EX) Cr)))))
		# The `eq` check `JRCXZ +18`: to the slot 2 ahead when rcx is 0, else into the padding before the next slot
		(theorem F p4cP3_jzZ ((L D class) (c0 p r m k p2 r2 m2 set))
			#"p4c_ok L D -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> pNat k -> paLT (pAdd k u2) (p4c_total L) -> r2 = r -> m2 = m -> p2 = pAdd (pAdd p u2) (Tb0 (Tb1 u4)) -> p4c_ph L D c0 (pAdd k u2) r m -> (x_state m2 p2 r2 /\ p4c_mem L D m2) /\ p4cK_pos L D c0 p2 r2 m2"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 10 n))))
					(let*
						((na (list 'Lsyl 'bk_addrNat (h 5)))
							(n3 (list 'sylc 'pAddNat (h 5) (list 'La1i (bkM-nat 2))))
							(MM (list 'opsSym (h 8))))
						(let*
							((R3 (bkS_nApp 'p4cK_ripLt (list (h 1) n3 (h 6) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))
								(P2 (list 'mEqTrd (h 9) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Taddeq1 (h 4))) (list 'mEqTrd (list 'Daddass na '(La1i tu2) (list 'La1i (bkM-nat 18))) (list 'mEqTrd (list 'La1i (list 'ax_mp (list 'Teqtr (bkM-add 2 18) (list 'Teqcom (bkM-mul 10 2))) 'Taddeq2)) (list 'sylc 'bk_addrPlus (h 5) (list 'La1i (bkM-nat 2)))))))))
							(let*
								((W (list 'mpbird (list 'Lsyl 'bkK_wordC (list 'mEqTrd P2 (list 'opsSym (list 'Dadd02 (list 'Lsyl 'bk_addrNat n3))))) (list 'sylc 'bkK_31w (list 'Lsyl 'anl R3) (list 'Lsyl 'anr R3)))))
								(with-dummies (aux1 aux2) (bkE 10 (list 'iand (list 'iand (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anll (h 2)) W (list 'Lsyl 'anr (h 2)) (h 7)))) (list 'mpbid (list 'Lsyl 'p4cK_mM MM) (h 3))) (list '!! 'opsUseNat 'k2 n3 (bkS_nApp 'p4cK_posSlot (list (list 'mEqTrd (list 'anwl P2) (list 'Lsyl 'bkLc_k_bk_addr_0 '(opsSym anrr))) (list 'mpbid (list 'Lsyl 'p4cK_phC '(opsSym anrr)) (list 'anwl (list 'mpbid (list 'Lsyl 'p4cK_phM MM) (list 'mpbid (list 'Lsyl 'p4cK_phR (list 'opsSym (h 7))) (h 10)))))))))))))))))
		(theorem F p4cP3_jrcxz ((L D class) (c0 tr p r m t k j M T q set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_ins L D j M T q (bk_eJrcxz (Tb0 (Tb1 u4))) -> p4c_mem L D m -> paLT (pAdd k u2) (p4c_total L) -> (x_reg r x_rcx = mz -> p4c_ph L D c0 (pAdd k u2) r m) -> (~ x_reg r x_rcx = mz -> p4c_ph L D c0 (ms k) r m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 12 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'p4c_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 5)) (list 'Lsyl 'anr IL))) (KE (list 'mEqTrd (list 'Lsyl 'x_atCong (h 5)) (bkS_nApp 'p4c_EAt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6) (h 8))))))
								(let* ((na (list 'Lsyl 'bk_addrNat nk)) (SL (bkS_nApp 'p4c_slotAt (list (h 1) (h 9) nk lk)))) (let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) na)) (RL (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))) (let* ((PL (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'mEqTrd (h 4) (list 'opsSym (list 'Dadd02 na)))) (list 'Lsyl 'anr RL)))) (let* ((K (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'p4c_exJrcxz (list slot (list 'La1i (bkM-nat 18)) (list 'La1i (bkM-lt 18 128)) (K np) (K PL) ins)))) (let* ((Z (lambda (x) (list 'Lsyl x 'anl))) (SR (list 'Lsyl 'anll EX)) (MM (list 'Lsyl 'anlr EX))) (let* ((CZ (list 'exp (bkS_nApp 'p4cP3_jzZ (list (Z (K (h 1))) (Z (K (h 3))) (Z (K (h 9))) (Z (K (h 4))) (Z (K nk)) (Z (K (h 10))) (Z SR) (Z MM) '(Lsyl anr anr) (list 'Lmpd '(Lsyl anl anr) (Z (K (h 11)))))))) (CN (list 'exp (bkS_nApp 'p4cK_jzN (list (Z (K (h 1))) (Z (K (h 3))) (Z (K (h 9))) (Z (K (h 4))) (Z (K (list 'iand (list 'Lsyl 'bkS_Tfin nk) lk))) (Z (K (list 'Lsyl 'anr SL))) (Z (K (list 'mpbird (list 'sylc 'bkK_nopC KE '(La1i mEqId)) '(La1i (!! ax_gen i bk_padE2))))) (Z SR) (Z MM) '(Lsyl anr anr) (list 'Lmpd '(Lsyl anl anr) (Z (K (h 12))))))))) (refine (bkE 12 (bkS_nApp 'p4cK_step (list (h 1) (h 2) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) '(La1i bk_nsJrcxz) (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list 'exp (list 'Lmpd (list 'Lsyl 'anr EX) (list 'eord CZ CN))))))))))))))))))))))))
		(theorem F p4cP3_szAS ((L J M T class) (bound f x y k set))
			#"bk_node L J M T = ir_op f (ir_l2 x y) k -> (f = ir_fAdd64 \/ f = ir_fSub64) -> p4c_size L J M T = u4"
			(bkE 2
				(list 'Lmpd '(La1i ir_catL2S)
					(sElim '(a9) (sApp 'p4c_sizeAS (list 'mEqTrd 'anll bkP3-nd9) 'anlr)))))
		(theorem F p4cP3_szEq ((L J M T class) (bound f x y k set))
			#"bk_node L J M T = ir_op f (ir_l2 x y) k -> f = ir_fEq64 -> p4c_size L J M T = Tb1 (Tb1 u1)"
			(bkE 2
				(list 'Lmpd '(La1i ir_catL2S)
					(sElim '(a9)
						(list 'Lsyl '(!! p4c_sizeEq f)
							(list 'mEqTrd (list 'mEqTrd 'anll bkP3-nd9) '(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anlr (La1i mEqId)))))))))
		(theorem F p4cP3_szLt ((L J M T class) (bound f x y k set))
			#"bk_node L J M T = ir_op f (ir_l2 x y) k -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> paLT u1 (p4c_size L J M T) /\ (paLT u2 (p4c_size L J M T) /\ paLT (Tb1 u1) (p4c_size L J M T))"
			(mm1-proof
				(let*
					((L3
							(lambda (e n)
								(let* ((lt (lambda (i) (list 'mpbird (list 'Lsyl 'ordLtCongR e) (list 'La1i (bkM-lt i n)))))) (list 'iand (lt 1) (list 'iand (lt 2) (lt 3)))))))
					(refine
						(bkE 2
							(list 'Lmpd (bkA 2 2)
								(list 'eord (list 'exp (L3 (sApp 'p4cP3_szAS (list 'Lsyl (bkA 2 1) 'anl) 'anr) 4)) (list 'exp (L3 (sApp 'p4cP3_szEq (list 'Lsyl (bkA 2 1) 'anl) 'anr) 7)))))))))
		# The phases. Hypotheses: 1 ok, 2 configuration, 3 state, 4 memory, 5 rip, 6 slot index, 7-8 position, 9 node shape,
		# 10 operation, 11 here, 12-13 argument values, then the phase
		(define (bkP3-AR n)
			(bkS_nApp 'p4cP3_binA
				(list (list 'Lsyl 'anl (bkA n 1)) (list 'Lsyl 'anl (bkA n 7)) (list 'Lsyl 'anr (bkA n 7))
					(list 'Lsyl 'anl (bkA n 8)) (bkA n 9) (list 'orld (bkA n 10)))))
		(define (bkP3-MB n U ph)
			(bkS_nApp 'p4cP3_mkB
				(list (U (bkA n 9)) (U (bkA n 10)) (U (bkA n 11)) (U (bkA n 12)) (U (bkA n 13)) ph)))
		(define (bkP3-MB%m n U ph)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (bkA n 9))
						(lambda (%v9)
							(tac-bind (mm1-call U (bkA n 10))
								(lambda (%v10) (tac-bind (mm1-call U (bkA n 11)) (lambda (%v11) (tac-bind (mm1-call U (bkA n 12)) (lambda (%v12) (tac-bind (mm1-call U (bkA n 13)) (lambda (%v13) (tac-return (list %v9 %v10 %v11 %v12 %v13 ph))))))))))))
					(lambda (%v14) (tac-return (bkS_nApp 'p4cP3_mkB %v14))))))
		(define (bkP3-NB n U c lt ph)
			(bkS_nApp 'p4cP3_nextB
				(list (U (list 'Lsyl 'anl (bkA n 1))) (U (bkA n 6)) (U (bkA n 7))
					(U (list 'Lsyl 'anl (bkA n 8))) (U (bkA n 14)) (list 'La1i (bkM-nat c))
					(list 'La1i (bkM-add c 1)) (U lt) ph)))
		(define (bkP3-NB%m n U c lt ph)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 1)))
						(lambda (%v15)
							(tac-bind (mm1-call U (bkA n 6))
								(lambda (%v16) (tac-bind (mm1-call U (bkA n 7)) (lambda (%v17) (tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 8))) (lambda (%v18) (tac-bind (mm1-call U (bkA n 14)) (lambda (%v19) (tac-bind (mm1-call U lt) (lambda (%v20) (tac-return (list %v15 %v16 %v17 %v18 %v19 (list 'La1i (bkM-nat c)) (list 'La1i (bkM-add c 1)) %v20 ph))))))))))))))
					(lambda (%v21) (tac-return (bkS_nApp 'p4cP3_nextB %v21))))))
		(define (bkP3-IB n path leaf) (bkS_nApp 'p4cP3_insB (list (bkA n 9) (bkP2-or path leaf))))
		(define (bkP3-SZ n) (bkS_nApp 'p4cP3_szLt (list (bkA n 9) (bkA n 10))))
		(define (bkP3-LE n fe c)
			(list 'mpbird (list 'Lsyl 'ordLtCongR (bkS_nApp 'p4cP3_szEq (list (bkA n 9) fe)))
				(list 'La1i (bkM-lt c 7))))
		(define (bkP3-WA n which)
			(bkS_nApp 'p4cS_fwordArg
				(list (bkA n 11) (list 'Lsyl (if (mm1-equal? which 'x) 'anrl 'anrr) (bkP3-AR n))
					(bkA n (if (mm1-equal? which 'x) 12 13)))))
		(define (bkP3-WI n which)
			(let* ((W (bkP3-WA n which)))
				(list 'sylc 'bkM_wrapId (list 'Lsyl 'indNatCv (list 'Lsyl 'anl W)) (list 'Lsyl 'anr W))))
		(define (bkP3-NN n which) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (bkP3-WA n which))))
		(theorem F p4cP3_b0 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f (ir_l2 x y) k1 -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 j M T g w s m -> ir_look g x va -> ir_look g y vb -> q = mz -> p4c_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkA 14 i))) (U (lambda (x) (list 'Lsyl x '(Lsyl anl anl))))
						(AR (bkP3-AR 14)))
					(let*
						((XA
								(bkS_nApp 'p4cK_xaLt (list (h 1) (list 'Lsyl 'anrl AR) (list 'sylc 'bkK_asym '(La1i bkS_enNat) (list 'Lsyl 'anl AR)))))
							(XV
								(bkS_nApp 'p4cK_argW (list (U (h 11)) (U (list 'Lsyl 'anrl AR)) (U (h 12)) 'anlr))))
						(let*
							((PH (bkP3-MB 14 U (bkP2-or '(orl orl orl orr) (list 'iand '(La1i mEqId) (list 'mEqTrd '(Lsyl anl anr) XV))))))
							(with-dummies (aux1)
								(bkE 14 (bkS_nApp 'p4cK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP3-IB 14 '(orl orl orl orl) (list 'iand (h 10) (list 'orld (list 'iand (h 14) '(La1i mEqId))))) (h 4) (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (bkP3-NB 14 U 0 (list 'Lsyl 'anl (bkP3-SZ 14)) PH))))))))))))))
		(theorem F p4cP3_b1 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f (ir_l2 x y) k1 -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 j M T g w s m -> ir_look g x va -> ir_look g y vb -> q = u1 -> x_reg r x_rax = va -> p4c_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkA 15 i))) (U (lambda (x) (list 'Lsyl x '(Lsyl anl anl))))
						(AR (bkP3-AR 15)))
					(let*
						((XA
								(bkS_nApp 'p4cK_xaLt (list (h 1) (list 'Lsyl 'anrr AR) (list 'sylc 'bkK_asym '(La1i bkS_enNat) (list 'Lsyl 'anl AR)))))
							(YV
								(bkS_nApp 'p4cK_argW (list (U (h 11)) (U (list 'Lsyl 'anrr AR)) (U (h 13)) 'anlr)))
							(RAX
								(list 'mEqTrd (bkS_nApp 'bkK_movO (list '(La1i pZeroNat) 'anr (list 'La1i (bkM-ne 0 1)))) (U (h 15)))))
						(let*
							((PH (bkP3-MB 15 U (bkP2-or '(orl orl orr) (list 'iand '(La1i mEqId) (list 'iand RAX (list 'mEqTrd '(Lsyl anl anr) YV)))))))
							(with-dummies (aux1)
								(bkE 15 (bkS_nApp 'p4cK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP3-IB 15 '(orl orl orl orl) (list 'iand (h 10) (list 'orrd (list 'iand (h 14) '(La1i mEqId))))) (h 4) (list 'La1i (list 'iani 'tu1 (bkM-lt 1 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (bkP3-NB 15 U 1 (list 'Lsyl 'anrl (bkP3-SZ 15)) PH))))))))))))))
		(theorem F p4cP3_b2 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f (ir_l2 x y) k1 -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 j M T g w s m -> ir_look g x va -> ir_look g y vb -> q = u2 -> x_reg r x_rax = va -> x_reg r x_rcx = vb -> p4c_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkA 16 i))) (V1 (lambda (x) (list 'Lsyl x 'anl)))
						(V2 (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((G (lambda (i) (V1 (h i)))) (UU (lambda (x) (V2 (V1 x))))
							(lt0 (list 'La1i (bkM-lt 0 16))) (lt1 (list 'La1i (bkM-lt 1 16))))
						(let*
							((NX (lambda (ph) (list '!! 'iald 'r2 (list 'exp (bkP3-NB 16 UU 2 (list 'Lsyl 'anrr (bkP3-SZ 16)) ph)))))
								(INS (lambda (path leaf) (bkS_nApp 'p4cP3_insB (list (G 9) (bkP2-or path leaf)))))
								(Q3 (lambda (path leaf) (bkP3-MB 16 UU (bkP2-or '(orl orr) (list 'iand '(La1i mEqId) (bkP2-or path leaf))))))
								(Qe (list 'iand (G 14) '(La1i mEqId))) (FE '(Lsyl anr anl)))
							(let*
								((CA (let* ((NS (list 'sylc 'pAddNat (list 'mpbird (list 'Lsyl 'bNatCong (G 15)) (V1 (bkP3-NN 16 'x))) (list 'mpbird (list 'Lsyl 'bNatCong (G 16)) (V1 (bkP3-NN 16 'y))))) (RAX (list 'mEqTrd '(Lsyl anll anr) (list 'Lsyl 'bkM_wrapCong (list 'sylc 'pAddEq (UU (h 15)) (UU (h 16))))))) (list 'exp (bkS_nApp 'p4cP3_slAdd (list (G 1) (G 2) (G 3) (G 5) (G 6) (G 7) (G 8) (INS '(orl orl orl orr) (list 'iand 'anr Qe)) (G 4) '(La1i tu1) lt1 '(La1i pZeroNat) lt0 (list 'Lsyl 'bkP3_wrapW NS) (NX (Q3 '(orl orl) (list 'iand FE RAX)))))))) (CS (let* ((EQ (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Lsyl 'Taddeq1 (list 'opsSym (UU (h 16))))) (list 'mEqTrd '(Lsyl anrr anr) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (UU (h 15))) (UU (bkP3-WI 16 'x))))))) (list 'exp (bkS_nApp 'p4cP3_slSub (list (G 1) (G 2) (G 3) (G 5) (G 6) (G 7) (G 8) (INS '(orl orl orr) (list 'iand 'anr Qe)) (G 4) '(La1i tu1) lt1 '(La1i pZeroNat) lt0 (NX (Q3 '(orl orr) (list 'iand FE (list 'iand '(Lsyl anrl anr) EQ))))))))) (CE (let* ((EQ (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Lsyl 'Taddeq1 (list 'opsSym (UU (h 15))))) (list 'mEqTrd '(Lsyl anrr anr) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (UU (h 16))) (UU (bkP3-WI 16 'y)))))) (RAX (list 'mEqTrd (bkS_nApp 'bkP3_arO (list '(La1i pZeroNat) '(Lsyl anl anr) (list 'La1i (bkM-ne 0 1)) (list 'La1i (bkM-ne 0 16)))) (UU (h 15))))) (list 'exp (bkS_nApp 'p4cP3_slSub (list (G 1) (G 2) (G 3) (G 5) (G 6) (G 7) (G 8) (INS '(orr) (list 'iand 'anr (bkP2-or '(orl orl orl orl) Qe))) (G 4) '(La1i pZeroNat) lt0 '(La1i tu1) lt1 (NX (Q3 '(orr) (list 'iand FE (list 'iand RAX (list 'iand '(Lsyl anrl anr) EQ)))))))))))
								(with-dummies (aux1) (bkE 16 (list 'Lmpd (h 10) (list 'eord (list 'eord CA CS) CE))))))))))
		# store of the result (phase `c`, `fe` the operation fact, `dj` the `p4c_advBin` disjunct, `sz` `c + 1 = size`) under `n`
		# hypotheses with the phase equation at 14
		(define (bkP3-ST n path leaf dj c sz)
			(mm1-lazy
				(let*
					((h (lambda (i) (bkA n i))) (V (lambda (x) (list 'Lsyl x 'anl))) (ENN '(La1i bkS_enNat))
						(AR (bkP3-AR n)))
					(let*
						((wj (list 'Lsyl 'anl (h 7))) (wM (list 'Lsyl 'anr (h 7)))
							(wT (list 'Lsyl 'anl (h 8)))
							(CL
								(bkS_nApp 'p4cK_caLt (list (h 1) ENN (bkS_nApp 'wrW_ltAddR (list ENN '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) (list 'Lsyl 'anl AR)))))))
						(let*
							((ADV (bkS_nApp 'p4c_advBin (list (V (h 1)) (V wj) (V wM) (V wT) (V (h 11)) (V (h 9)) (V (h 12)) (V (h 13)) (list 'orld (V dj)) 'anr)))
								(FIN (bkS_nApp 'p4cP3_fin (list (V (V (h 1))) (V (V (h 6))) (V (V (h 7))) (V (V wT)) (V (V (h 14))) (list 'La1i (bkM-nat c)) (V (V sz)) (V (V (list 'Lsyl 'orl (list 'Lsyl 'bkP3_isOp (h 9))))) 'anr))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
								(bkE n (bkS_nApp 'p4cK_st (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP3-IB n path leaf) (h 4) (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))) (list 'Lsyl 'anl CL) (list 'Lsyl 'anr CL) (list 'Lsyl 'p4cP2_caNlt ENN) (list '!! 'iald 'm2 (list 'exp (list 'Lmpd ADV (sElim '(g2 s2) FIN)))))))))))))
		(theorem F p4cP3_b3as ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f (ir_l2 x y) k1 -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 j M T g w s m -> ir_look g x va -> ir_look g y vb -> q = Tb1 u1 -> (f = ir_fAdd64 /\ x_reg r x_rax = a64_wrap (pAdd va vb) \/ f = ir_fSub64 /\ (x_word (x_reg r x_rax) /\ a64_wrap (pAdd vb (x_reg r x_rax)) = va)) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let*
					((FAS
							(list 'Lmpd (bkA 15 15)
								'(eord (exp (orld (Lsyl anl anr))) (exp (orrd (Lsyl anl anr)))))))
					(bkP3-ST 15 '(orl orr) (list 'iand FAS (list 'iand (bkA 15 14) '(La1i mEqId)))
						(list 'orld (bkA 15 15)) 3
						(list 'mEqTrd (list 'La1i (bkM-add 3 1))
							(list 'opsSym (bkS_nApp 'p4cP3_szAS (list (bkA 15 9) FAS))))))))
		(theorem F p4cP3_b6 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f (ir_l2 x y) k1 -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 j M T g w s m -> ir_look g x va -> ir_look g y vb -> q = Tb0 (Tb1 u1) -> f = ir_fEq64 -> (va = vb /\ x_reg r x_rax = u1 \/ ~ va = vb /\ x_reg r x_rax = mz) -> p4c_next L D c0 tr t"
			(mm1-proof
				(bkP3-ST 16 '(orr)
					(list 'iand (bkA 16 15) (bkP2-or '(orr) (list 'iand (bkA 16 14) '(La1i mEqId))))
					(list 'orrd (list 'iand (bkA 16 15) (bkA 16 16))) 6
					(list 'mEqTrd (list 'La1i (bkM-add 6 1))
						(list 'opsSym (bkS_nApp 'p4cP3_szEq (list (bkA 16 9) (bkA 16 15))))))))
		(theorem F p4cP3_b3e ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f (ir_l2 x y) k1 -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 j M T g w s m -> ir_look g x va -> ir_look g y vb -> q = Tb1 u1 -> f = ir_fEq64 -> x_reg r x_rax = va -> x_word (x_reg r x_rcx) -> a64_wrap (pAdd va (x_reg r x_rcx)) = vb -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 18 i))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let* ((RCX (bkS_nApp 'bkK_movO (list '(La1i tu1) 'anr (list 'La1i (bkM-ne 1 0))))))
						(let*
							((PH (bkP3-MB 18 U (bkP2-or '(orr) (list 'iand (U (h 15)) (bkP2-or '(orl orl) (list 'iand '(La1i mEqId) (list 'iand '(Lsyl anl anr) (list 'iand (list 'mpbird (list 'Lsyl 'bkK_wordC RCX) (U (h 17))) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Lsyl 'Taddeq2 RCX)) (U (h 18))))))))))))
							(with-dummies (aux1)
								(bkE 18 (bkS_nApp 'p4cK_movI (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP3-IB 18 '(orr) (list 'iand (h 15) (bkP2-or '(orl orl orl orr) (list 'iand (h 14) '(La1i mEqId))))) (h 4) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) (list 'La1i (list 'iani 'tu1 (bkM-lt 1 18446744073709551616))) (list '!! 'iald 'r2 (list 'exp (bkP3-NB 18 U 3 (bkP3-LE 18 (h 15) 4) PH))))))))))))
		(theorem F p4cP3_b5 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f (ir_l2 x y) k1 -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 j M T g w s m -> ir_look g x va -> ir_look g y vb -> q = Tb1 u2 -> f = ir_fEq64 -> ~ va = vb -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 16 i))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((PH
								(bkP3-MB 16 U (bkP2-or '(orr) (list 'iand (U (h 15)) (bkP2-or '(orr) (list 'iand '(La1i mEqId) (list 'orrd (list 'iand (U (h 16)) '(Lsyl anl anr))))))))))
						(with-dummies (aux1)
							(bkE 16
								(bkS_nApp 'p4cK_movI (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP3-IB 16 '(orr) (list 'iand (h 15) (bkP2-or '(orl orr) (list 'iand (h 14) '(La1i mEqId))))) (h 4) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) '(La1i entryZeroWord) (list '!! 'iald 'r2 (list 'exp (bkP3-NB 16 U 5 (bkP3-LE 16 (h 15) 6) PH)))))))))))
		(theorem F p4cP3_b4 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> bk_node L j M T = ir_op f (ir_l2 x y) k1 -> (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) -> p4c_here L D c0 j M T g w s m -> ir_look g x va -> ir_look g y vb -> q = u4 -> f = ir_fEq64 -> x_reg r x_rax = u1 -> x_word (x_reg r x_rcx) -> a64_wrap (pAdd va (x_reg r x_rcx)) = vb -> p4c_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkA 18 i))) (U (lambda (x) (list 'Lsyl x 'anl)))
						(H4 (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))))
					(let*
						((PL
								(bkS_nApp 'p4cP3_plusB (list (list 'Lsyl 'anl (h 1)) (h 6) (h 7) (list 'Lsyl 'anl (h 8)) (h 14) (list 'La1i (bkM-nat 4)) (list 'La1i (bkM-nat 2)) (list 'La1i (bkM-add 4 2)) (bkP3-LE 18 (h 15) 6))))
							(nva (bkP3-NN 18 'x)) (E4 (bkP3-WI 18 'x)))
						(let*
							((VEQ (list 'mEqTrd (list 'opsSym (U E4)) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'opsSym (list 'mEqTrd (list 'Lsyl 'Taddeq2 'anr) (list 'Dadd02 (U nva))))) (U (h 18)))))
								(R1 (sApp 'bkS_fRsub (H4 (h 17)) (H4 (h 18)) 'anr))
								(R0 (sApp 'bkS_fRsub '(La1i entryZeroWord) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Dadd02 (H4 nva))) (list 'mEqTrd (H4 E4) '(Lsyl anr anl))) 'anr))
								(SHC (list 'Lsyl 'bkS_shcSub (list 'iand (list 'Lsyl (bkP3-WA 18 'y) '(Lsyl anl anl)) (list 'Lsyl (bkP3-WA 18 'x) '(Lsyl anl anl))))))
							(let*
								((NE (list 'mtd 'anr (list 'exp (list 'Lmpd SHC (sElim '(c) (list 'mEqTrd R1 (list 'opsSym R0))))))))
								(let* ((PH6 (bkP3-MB 18 U (bkP2-or '(orr) (list 'iand (U (h 15)) (bkP2-or '(orr) (list 'iand '(La1i mEqId) (list 'orld (list 'iand VEQ (U (h 16)))))))))) (PH5 (bkP3-MB 18 U (bkP2-or '(orr) (list 'iand (U (h 15)) (bkP2-or '(orl orr) (list 'iand '(La1i mEqId) NE))))))) (with-dummies (aux1 aux2 aux3) (bkE 18 (bkS_nApp 'p4cP3_jrcxz (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP3-IB 18 '(orr) (list 'iand (h 15) (bkP2-or '(orl orl orr) (list 'iand (h 14) '(La1i mEqId))))) (h 4) (list 'Lsyl 'anl PL) (list 'exp (list 'Lmpd PH6 (list 'Lsyl (list 'Lsyl 'anr PL) 'anl))) (list 'exp (bkP3-NB 18 U 4 (bkP3-LE 18 (h 15) 5) PH5)))))))))))))
		(theorem F p4cU_ins ((L D J M T Q class) (bound f x y k set) (E (class x y)))
			#"bk_node L J M T = ir_op f (ir_l2 x y) k -> f = ir_fLtU64 -> bk_ltCode (p4c_xa L (bk_en L J M T) x) (p4c_xa L (bk_en L J M T) y) (p4c_ca L (bk_en L J M T)) Q E -> p4c_ins L D J M T Q E"
			(bkE 3
				(list 'Lmpd '(La1i ir_catL2S)
					(sElim '(a9)
						(list 'Lsyl 'orl (sApp 'p4cI_ltI
							'(mEqTrd (Lsyl anll anl) (bkS_n3Eq (La1i mEqId) (opsSym anr) (La1i mEqId)))
							'anr '(Lsyl anlr anl) '(Lsyl anr anl)))))))
		(theorem F p4cU_size ((L J M T class) (bound f x y k set))
			#"bk_node L J M T = ir_op f (ir_l2 x y) k -> f = ir_fLtU64 -> p4c_size L J M T = bk_ltN"
			(bkE 2
				(list 'Lmpd '(La1i ir_catL2S)
					(sElim '(a9)
						(list 'Lsyl '(!! p4c_sizeLt f)
							(list 'mEqTrd (list 'mEqTrd 'anll bkP3-nd9) '(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anlr (La1i mEqId)))))))))
		(def F local p4cU_env ((L D class) (c0 tr p r m t k j M T q f x y k1 g w s va vb set)) wff
			#"p4c_ok L D /\ a64_cfg p r m tr t /\ x_state m p r /\ p4c_mem L D m /\ p = bk_addr k /\ k = p4c_idx L j M T q /\ (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) /\ bk_node L j M T = ir_op f (ir_l2 x y) k1 /\ f = ir_fLtU64 /\ p4c_here L D c0 j M T g w s m /\ ir_look g x va /\ ir_look g y vb")
		(define (bkU-args)
			(sApp 'p4cP3_binA (list 'Lsyl 'anl (bkU-h 1)) (list 'Lsyl 'anl (bkU-h 7))
				(list 'Lsyl 'anr (bkU-h 7)) (list 'Lsyl 'anl (bkU-h 8)) (bkU-h 9) (list 'orrd (bkU-h 10))))
		(define (bkU-sz) (sApp 'p4cU_size (bkU-h 9) (bkU-h 10)))
		(define (bkU-lt c) (list 'mpbird (list 'Lsyl 'ordLtCongR (bkU-sz)) (list 'La1i (bkM-lt c 14))))
		(define (bkU-xw w)
			(define v
				(sApp 'p4cS_fwordArg (bkU-h 11) (list 'Lsyl (if (mm1-truthy w) 'anrl 'anrr) (bkU-args))
					(bkU-h (if (mm1-truthy w) 12 13))))
			(list 'iand (list 'Lsyl 'indNatCv (list 'Lsyl 'anl v)) (list 'Lsyl 'anr v)))
		(define (bkU-nx up i qe state) (define (h k) (up (bkU-h k))) (define ph (bkU-ph up (+ i 1) state))
			(sApp 'p4cU_next (list 'Lsyl 'anl (h 1)) (h 6) (h 7) (list 'Lsyl 'anl (h 8)) qe
				(list 'La1i (bkM-nat i)) (list 'La1i (bkM-add i 1)) (up (bkU-lt (+ i 1))) ph))
		(define (bkU-nx%m up i qe state)
			(mm1-lazy
				(letrec ((h (lambda (k) (mm1-lazy (mm1-call up (bkU-h k))))))
					(tac-bind (bkU-ph%m up (+ i 1) state)
						(lambda (ph)
							(tac-bind (tac-bind (h 1) (lambda (%v32) (tac-return (list 'Lsyl 'anl %v32))))
								(lambda (%v34) (tac-bind (h 6) (lambda (%v35) (tac-bind (h 7) (lambda (%v36) (tac-bind (tac-bind (h 8) (lambda (%v33) (tac-return (list 'Lsyl 'anl %v33)))) (lambda (%v37) (tac-bind (mm1-call up (bkU-lt (+ i 1))) (lambda (%v38) (tac-return (sApp 'p4cU_next %v34 %v35 %v36 %v37 qe (list 'La1i (bkM-nat i)) (list 'La1i (bkM-add i 1)) %v38 ph)))))))))))))))))
		(define bkU-exec
			(mm1-fix-variadic
				(lambda (bkU-exec %args)
					(let*
						((th (list-ref %args 0)) (up (list-ref %args 1)) (i (list-ref %args 2))
							(qe (list-ref %args 3)) (more (list-tail %args 4))) (define (h k) (up (bkU-h k)))
						(bkS_nApp th
							(sem-app
								(list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (sApp 'p4cU_ins (h 9) (h 10) (iOr 14 (+ i 1) (list 'iand qe '(La1i mEqId)))) (h 4))
								more))))))
		(define bkU-exec%m
			(mm1-fix-variadic
				(lambda (bkU-exec%m %args)
					(let*
						((th (list-ref %args 0)) (up (list-ref %args 1)) (i (list-ref %args 2))
							(qe (list-ref %args 3)) (more (list-tail %args 4)))
						(mm1-lazy
							(letrec ((h (lambda (k) (mm1-lazy (mm1-call up (bkU-h k))))))
								(tac-bind (tac-bind (tac-bind (h 1) (lambda (%v41) (tac-bind (h 2) (lambda (%v42) (tac-bind (h 3) (lambda (%v43) (tac-bind (h 5) (lambda (%v44) (tac-bind (h 6) (lambda (%v45) (tac-bind (h 7) (lambda (%v46) (tac-bind (h 8) (lambda (%v47) (tac-bind (tac-bind (h 9) (lambda (%v39) (tac-bind (h 10) (lambda (%v40) (tac-return (sApp 'p4cU_ins %v39 %v40 (iOr 14 (+ i 1) (list 'iand qe '(La1i mEqId))))))))) (lambda (%v48) (tac-bind (h 4) (lambda (%v49) (tac-return (list %v41 %v42 %v43 %v44 %v45 %v46 %v47 %v48 %v49)))))))))))))))))))) (lambda (%v50) (tac-return (sem-app %v50 more)))) (lambda (%v51) (tac-return (bkS_nApp th %v51))))))))))
		(define (bkU-load i dest)
			(mm1-lazy
				(let ((first (= i 0)))
					(let ((left (mm1-not (= i 1))))
						(letrec ((u (lambda (p) (list 'anwl p))))
							(letrec ((v (lambda (p) (list 'anwll (u p)))))
								(let ((qe (if (mm1-truthy first) 'anr 'anrl))) (let ((arg (list 'Lsyl (if (mm1-truthy left) 'anrl 'anrr) (bkU-args)))) (let ((addr (sApp 'p4cK_xaLt (bkU-h 1) arg (list 'sylc 'bkK_asym '(La1i bkS_enNat) (list 'Lsyl 'anl (bkU-args)))))) (let ((value (list 'mEqTrd '(Lsyl anl anr) (sApp 'p4cK_argW (v (bkU-h 11)) (v arg) (v (bkU-h (if (mm1-truthy left) 12 13))) 'anlr)))) (letrec ((keep (lambda (j) (sApp 'bkK_movO (list 'La1i (bkM-nat j)) 'anr (list 'La1i (bkM-ne j dest)))))) (let ((old '(anwll anrr))) (let ((state (if (mm1-truthy first) value (if (= i 1) (list 'iand (list 'mEqTrd (keep 1) old) value) (list 'iand (list 'iand (list 'mpbird (list 'Lsyl 'bkU_candidateC (keep 2)) (list 'Lsyl 'anl old)) (list 'mpbird (list 'Lsyl 'bkU_topC (keep 0)) (list 'Lsyl 'anr old))) value))))) (with-dummies (aux1) (list 'exp (bkU-exec 'p4cK_ld u i qe (list 'La1i (list 'iani (bkM-nat dest) (bkM-lt dest 8))) (u (list 'Lsyl 'anl addr)) (u (list 'Lsyl 'anr addr)) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (bkU-nx v i (list 'anwll qe) state)))))))))))))))))))))
		(theorem F p4cU_b0 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = mz -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-load 0 1)))
		(theorem F p4cU_b1 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = u1 /\ x_reg r x_rcx = va -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-load 1 0)))
		(theorem F p4cU_b8 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = u8 /\ (bk_ltCandidate va vb (x_reg r x_rdx) /\ bk_topBit bk_half64 vb (x_reg r x_rax)) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-load 8 1)))
		(define (bkU-move i src dst)
			(mm1-lazy
				(letrec ((u (lambda (p) (list 'anwl p))))
					(letrec ((v (lambda (p) (list 'anwll p))))
						(letrec ((reg (lambda (n) (list 'La1i (bkM-nat n)))))
							(letrec ((lim (lambda (n) (list 'La1i (bkM-lt n 16)))))
								(let ((sw (list 'bkU_regW (u (bkU-h 3)) (reg src) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'La1i (bkM-suc 16))) (list 'La1i (bkM-lt src 17)))))) (letrec ((keep (lambda (j) (sApp 'bkK_movO (reg j) 'anr (list 'La1i (bkM-ne j dst)))))) (let ((old '(anwl anrr))) (let ((a (list 'Lsyl 'anl old))) (let ((b (list 'Lsyl 'anr old))) (letrec ((cg (lambda (th e p) (list 'mpbird (list 'Lsyl th e) p)))) (let ((state (let ((%m52 i)) (cond ((mm1-equal? %m52 4) (list 'iand (cg 'bkU_candidateC '(Lsyl anl anr) a) (list 'mEqTrd (keep 0) b))) ((mm1-equal? %m52 5) (list 'iand (cg 'bkU_candidateC (keep 2) a) (list 'mEqTrd '(Lsyl anl anr) b))) ((mm1-equal? %m52 7) (list 'iand (cg 'bkU_candidateC (keep 2) a) (cg 'bkU_topC '(Lsyl anl anr) b))) ((mm1-equal? %m52 12) (cg 'bkU_resC '(Lsyl anl anr) old)) (else (error "match: no arm matches" %m52)))))) (with-dummies (aux1) (list 'exp (bkU-exec 'p4cU_slMove u i 'anrl (reg src) (lim src) (reg dst) (lim dst) sw (list '!! 'iald 'r2 (list 'exp (bkU-nx v i '(anwl anrl) state)))))))))))))))))))
		(theorem F p4cU_b4 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = u4 /\ (bk_ltCandidate va vb (x_reg r x_rcx) /\ x_reg r x_rax = vb) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-move 4 1 2)))
		(theorem F p4cU_b5 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = Tb1 u2 /\ (bk_ltCandidate va vb (x_reg r x_rdx) /\ x_reg r x_rax = vb) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-move 5 0 1)))
		(theorem F p4cU_b7 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = Tb1 (Tb1 u1) /\ (bk_ltCandidate va vb (x_reg r x_rdx) /\ bk_topBit bk_half64 vb (x_reg r x_rcx)) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-move 7 1 0)))
		(theorem F p4cU_b12 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = Tb0 (Tb0 (Tb1 u1)) /\ bk_ltResult va vb (x_reg r x_rax) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-move 12 0 2)))
		(define (bkU-shift i)
			(mm1-lazy
				(letrec ((v (lambda (p) (list 'anwll p))))
					(let ((old '(anwl anrr)))
						(let ((l (list 'Lsyl 'anl old)))
							(let ((r (list 'Lsyl 'anr old)))
								(let ((ar '(Lsyl anrr anr))) (let ((dst (list 'Lsyl 'anll ar))) (let ((q '(bkU_shiftQ (Lsyl anl anr) (Lsyl anrl anr)))) (letrec ((xw (lambda (w) (v (bkU-xw w))))) (let ((cand (bkU-cg 'bkU_candidateC (bkU-keepA 2 ar) (if (= i 9) (list 'Lsyl 'anl l) l)))) (let ((state (if (= i 3) (list 'iand (bkU-cg 'bkU_candidateC dst (list 'bkU_hiDiff (xw #true) (xw #false) l q)) (list 'mEqTrd (bkU-keepA 0 ar) r)) (let* ((bit (bkU-cg 'bkU_topC dst (list 'bkU_qTop (xw (= i 9)) (list 'mpbid (list 'Lsyl 'bkU_quotX r) q))))) (if (= i 6) (list 'iand cand bit) (list 'iand (list 'iand cand (bkU-cg 'bkU_topC (bkU-keepA 0 ar) (list 'Lsyl 'anr l))) bit)))))) (with-dummies (aux1) (list 'exp (bkU-exec 'p4cK_shr bkU-up i 'anrl (list 'La1i (bkM-nat 63)) (list 'La1i (bkM-lt 63 64)) (list '!! 'iald 'r2 (list '!! 'iald 'q2 (list '!! 'iald 't2 (list 'exp (bkU-nx v i '(anwl anrl) state))))))))))))))))))))
		(theorem F p4cU_b3 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = Tb1 u1 /\ (bk_ltDiff va vb (x_reg r x_rcx) /\ x_reg r x_rax = vb) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-shift 3)))
		(theorem F p4cU_b6 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = Tb0 (Tb1 u1) /\ (bk_ltCandidate va vb (x_reg r x_rdx) /\ x_reg r x_rcx = vb) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-shift 6)))
		(theorem F p4cU_b9 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = Tb1 u4 /\ ((bk_ltCandidate va vb (x_reg r x_rdx) /\ bk_topBit bk_half64 vb (x_reg r x_rax)) /\ x_reg r x_rcx = va) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-shift 9)))
		(define (bkU-sub i)
			(mm1-lazy
				(letrec ((v (lambda (p) (list 'anwll p))))
					(let ((old '(anwl anrr)))
						(let ((l (list 'Lsyl 'anl old)))
							(let ((r (list 'Lsyl 'anr old)))
								(let ((a (bkU-keepA 0 '(Lsyl anl anr)))) (let ((d (bkU-keepA 2 '(Lsyl anl anr)))) (let ((state (if (= i 2) (list 'iand (list 'iand '(Lsyl anrl anr) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Lsyl 'Taddeq1 (list 'opsSym r))) (list 'mEqTrd '(Lsyl anrr anr) (list 'Lsyl 'bkM_wrapCong l)))) (list 'mEqTrd a r)) (bkU-cg 'bkU_selD d (bkU-cg 'bkU_selA a (list 'bkU_select (v (bkU-xw #true)) (v (bkU-xw #false)) r (list 'Lsyl 'anr l) (list 'Lsyl 'anl l) '(Lsyl anr anr))))))) (refine (list 'exp (bkU-exec 'p4cP3_slSub bkU-up i 'anrl '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) '(La1i tu1) (list 'La1i (bkM-lt 1 16)) (list '!! 'iald 'r2 (list 'exp (bkU-nx v i '(anwl anrl) state)))))))))))))))
		(theorem F p4cU_b2 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = u2 /\ (x_reg r x_rcx = va /\ x_reg r x_rax = vb) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-sub 2)))
		(theorem F p4cU_b10 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = Tb0 (Tb1 u2) /\ ((bk_ltCandidate va vb (x_reg r x_rdx) /\ bk_topBit bk_half64 vb (x_reg r x_rax)) /\ bk_topBit bk_half64 va (x_reg r x_rcx)) -> p4c_next L D c0 tr t"
			(mm1-proof (bkU-sub 10)))
		(theorem F p4cU_b11 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = Tb1 (Tb1 u2) /\ bk_ltSelect va vb (x_reg r x_rax) (x_reg r x_rcx) (x_reg r x_rdx) -> p4c_next L D c0 tr t"
			(mm1-proof
				(letrec ((u (lambda (p) (list 'anwl p))))
					(letrec ((v (lambda (p) (list 'anwll p))))
						(letrec ((h (lambda (k) (u (bkU-h k)))))
							(let
								((pl (sApp 'p4cU_plus (list 'Lsyl 'anl (h 1)) (h 6) (h 7) (list 'Lsyl 'anl (h 8)) 'anrl (list 'La1i (bkM-nat 11)) '(La1i tu2) (list 'La1i (bkM-add 11 2)) (u (bkU-lt 13)))))
								(with-dummies (aux1 aux2 aux3) (list 'exp (bkU-exec 'p4cP3_jrcxz u 11 'anrl (list 'Lsyl 'anl pl) (list 'exp (list 'Lmpd (bkU-ph v 13 '(Lmpd anr (Lsyl anl (anwl anrr)))) (u (list 'Lsyl 'anr pl)))) (list 'exp (bkU-nx v 11 '(anwl anrl) '(Lmpd anr (Lsyl anr (anwl anrr))))))))))))))
		(theorem F p4cU_b13 ((L D class) (c0 tr p r m t k j M T q set) (bound f x y k1 g w s va vb set))
			#"p4cU_env L D c0 tr p r m t k j M T q f x y k1 g w s va vb -> q = Tb1 (Tb0 (Tb1 u1)) /\ bk_ltResult va vb (x_reg r x_rdx) -> p4c_next L D c0 tr t"
			(mm1-proof
				(letrec ((u (lambda (p) (list 'anwl p))))
					(letrec ((v (lambda (p) (list 'anwll p))))
						(letrec ((h (lambda (k) (v (bkU-h k)))))
							(let ((en '(La1i bkS_enNat)))
								(let ((addr (sApp 'p4cK_caLt (bkU-h 1) en (sApp 'wrW_ltAddR en '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) (list 'Lsyl 'anl (bkU-args)))))) (let ((adv (sApp 'p4c_advBin (h 1) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) (h 11) (h 9) (h 12) (h 13) (list 'orrd (list 'iand (h 10) '(anwl anrr))) 'anr))) (let ((fin (sApp 'p4cP3_fin (u (h 1)) (u (h 6)) (u (h 7)) (u (list 'Lsyl 'anl (h 8))) '(anwll anrl) (list 'La1i (bkM-nat 13)) (list 'mEqTrd (list 'La1i (bkM-add 13 1)) (list 'opsSym (u (v (bkU-sz))))) (u (list 'orld (list 'Lsyl 'bkP3_isOp (h 9)))) 'anr))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (list 'exp (bkU-exec 'p4cK_st u 13 'anrl (list 'La1i (list 'iani 'tu2 (bkM-lt 2 8))) (u (list 'Lsyl 'anl addr)) (u (list 'Lsyl 'anr addr)) (list 'Lsyl 'p4cP2_caNlt en) (list '!! 'iald 'm2 (list 'exp (list 'Lmpd adv (sElim '(g2 s2) fin))))))))))))))))
		(theorem F p4c_stepLt ((L D class) (c0 w tr p r m t k j M T q set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phLt L D c0 j M T q r m -> p4c_next L D c0 tr t"
			(mm1-proof
				(let ((base (map (lambda (n) (list 'Lsyl (bkA 9 n) 'anl)) '(1 3 4 5 6 7 8 9))))
					(let
						((parts
								'((Lsyl anll (Lsyl anl anr)) (Lsyl anlr (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr)) (Lsyl anll (Lsyl anr anr)) (Lsyl anlr (Lsyl anr anr)))))
						(let
							((env (foldl (sem-app (cdr base) parts) (car base) (lambda (a b) (list 'iand a b)))))
							(let
								((cases (map (lambda (th) (list 'Lsyl th env)) '(p4cU_b0 p4cU_b1 p4cU_b2 p4cU_b3 p4cU_b4 p4cU_b5 p4cU_b6 p4cU_b7 p4cU_b8 p4cU_b9 p4cU_b10 p4cU_b11 p4cU_b12 p4cU_b13))))
								(refine (bkE 9 (bkP2-ex '(f x y k1 g w9 s va vb) (list 'Lmpd '(Lsyl anrr anr) (foldl (cdr cases) (car cases) (lambda (a b) (list 'eord a b)))))))))))))
		# Steps of `add`, `sub` and `eq`
		(theorem F p4c_stepBin ((L D class) (c0 w tr p r m t k j M T q set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phBin L D c0 j M T q r m -> p4c_next L D c0 tr t"
			(mm1-proof
				(let*
					((base (map (lambda (n) (list 'Lsyl (bkA 9 n) 'anl)) '(1 3 4 5 6 7 8 9)))
						(parts
							'((Lsyl anll (Lsyl anl anr)) (Lsyl anlr (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr))
								(Lsyl anll (Lsyl anr anr)) (Lsyl anlr (Lsyl anr anr)))))
					(let*
						((A1
								(lambda (d . xs) (bkP2-cat (map (lambda (x) (list 'Lsyl x d)) (bkP2-cat base parts)) xs)))
							(FE '(Lsyl anl (Lsyl anr anl))))
						(let*
							((C0 (list 'exp (bkS_nApp 'p4cP3_b0 (A1 'anl 'anr))))
								(C1 (list 'exp (bkS_nApp 'p4cP3_b1 (A1 'anl '(Lsyl anl anr) '(Lsyl anr anr)))))
								(C2 (list 'exp (bkS_nApp 'p4cP3_b2 (A1 'anl '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anrr anr)))))
								(C3 (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'exp (bkS_nApp 'p4cP3_b3as (A1 '(Lsyl anl anl) '(Lsyl anl (Lsyl anr anl)) 'anr))) (list 'exp (bkS_nApp 'p4cP3_b3e (A1 '(Lsyl anl anl) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anl (Lsyl anrr anr)) '(Lsyl anr (Lsyl anrr anr)))))))))
								(C4 (list 'exp (bkS_nApp 'p4cP3_b4 (A1 '(Lsyl anl anl) '(Lsyl anl anr) FE '(Lsyl anrl anr) '(Lsyl anl (Lsyl anrr anr)) '(Lsyl anr (Lsyl anrr anr))))))
								(C5 (list 'exp (bkS_nApp 'p4cP3_b5 (A1 '(Lsyl anl anl) '(Lsyl anl anr) FE '(Lsyl anr anr)))))
								(C6 (list 'exp (bkS_nApp 'p4cP3_b6 (A1 '(Lsyl anl anl) '(Lsyl anl anr) FE '(Lsyl anr anr))))))
							(refine
								(bkE 9 (bkP2-ex '(f x y k1 g w9 s va vb) (list 'Lmpd '(Lsyl anrr anr) (list 'eord (list 'eord (list 'eord (list 'eord C0 C1) C2) C3) (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'eord C4 C5) C6)))))))))))))))
