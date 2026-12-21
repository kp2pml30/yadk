# Forward node steps of the conversions `shr32`, `shl32`, `zext8`, `trunc8`: load, operation, store
(define-library (R3.1.3 fwd un)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd byte) F) byte:)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-nat bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sElim sExps sH sUp)
		(only (R3.1.3 fwd src) p4t-p p4t-ls p4t-lv))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/un"))
		(import-unit F byte:F)
		(theorem F p4t_n1 () #"pNat u1" (bkM-nat 1))
		(theorem F p4t_n2 () #"pNat u2" (bkM-nat 2))
		(theorem F p4t_n3 () #"pNat (Tb1 u1)" (bkM-nat 3))
		(theorem F p4t_n4 () #"pNat u4" (bkM-nat 4))
		(theorem F p4t_n6 () #"pNat (Tb0 (Tb1 u1))" (bkM-nat 6))
		(theorem F p4t_n7 () #"pNat (Tb1 (Tb1 u1))" (bkM-nat 7))
		(theorem F p4t_n8 () #"pNat u8" (bkM-nat 8))
		(theorem F p4t_n20 () #"pNat u20" (bkM-nat 32))
		(theorem F p4t_l20 () #"paLT u20 u40" (bkM-lt 32 64))
		(theorem F p4t_l03 () #"paLT mz (Tb1 u1)" (bkM-lt 0 3))
		(theorem F p4t_l13 () #"paLT u1 (Tb1 u1)" (bkM-lt 1 3))
		(theorem F p4t_l23 () #"paLT u2 (Tb1 u1)" (bkM-lt 2 3))
		(theorem F p4t_l864 () #"paLT word_mod8 word_mod64" (bkM-lt 256 18446744073709551616))
		(theorem F p4t_s01 () #"ms mz = u1" (bkM-suc 0))
		(theorem F p4t_s12 () #"ms u1 = u2" (bkM-suc 1))
		(theorem F p4t_s23 () #"ms u2 = Tb1 u1" (bkM-suc 2))
		(theorem F p4t_a82 () #"pAdd u8 u2 = bk_ten" (bkM-add 8 2))
		(theorem F p4t_a46 () #"pAdd u4 (Tb0 (Tb1 u1)) = bk_ten" (bkM-add 4 6))
		(theorem F p4t_a37 () #"pAdd (Tb1 u1) (Tb1 (Tb1 u1)) = bk_ten" (bkM-add 3 7))
		# One slot of a node: its instruction of length `J`, its `N` octets of padding, then the next slot
		(theorem F p4t_walk ((L D class) (j M T set) (Y class) (p r set) (bound tr set) (Q Q2 E R S W0 W J N class))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> pNat Q -> paLT Q (p4c_size L j M T) -> ms Q = Q2 -> p4_ins W0 (bk_addr (p4c_idx L j M T Q)) R (pAdd (bk_addr (p4c_idx L j M T Q)) J) S W -> bk_slot W (bk_addr (p4c_idx L j M T Q)) E -> pNat J -> pNat N -> pAdd J N = bk_ten -> p4t_nops E J -> ir_isSet S -> ir_isSet W -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T Q)) R W0 -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T Q2)) S W"
			(let* ((h (lambda (i) (sH 16 i)))
					(nK (sApp 'p4t_idxNatQ (h 1) (h 2) (h 3) (h 4) (h 5) (h 6)))
					(nP `(Lsyl bk_addrNat ,nK))
					(s1 (sApp 'p4t_advN (h 8) `(Lsyl bkLc_natSet (sylc pAddNat ,nP ,(h 10))) (h 14) (h 15) (h 16)))
					(s2 (sApp 'p4t_pads (h 9) nP (h 14) (h 15) (h 10) (h 11) (h 12) (h 13) s1))
					(NX `(mEqTrd ,(sApp 'p4t_nextSlot (h 1) (h 2) (h 3) (h 4) (h 5) nK) (Lsyl bkL_addrCong (Lsyl p4cLc_k_idx_4 ,(h 7))))))
				(sExps 16 `(mpbid (Lsyl p4t_seenCongP ,NX) ,s2))))
		(theorem F p4t_divW ((v q set) (bound t set))
			#"pNat q -> word_div v u100000000 q -> E. t n1f_div v (a64_pow2 u20) q t"
			(sExps 2
				`(Lmpd ,(sH 2 2)
					(!! eximd t
						(exp
							(iand
								(iand (Lsyl ,(sH 2 1) anl)
									(iand (Lsyl indNatCv (Lsyl anll anr)) (mpbird (Lsyl ordLtCongR (La1i p4cB_pw32)) (Lsyl anlr anr))))
								(opsSym (mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq2 (La1i p4cB_pw32))) (Lsyl anr anr)))))))))
		# The operation slot of a conversion, from the register `p4c_ureg f` holding `v`; `q` its result
		(theorem F p4t_uopLo ((Y class) (p r f v set) (bound tr set) (M K B class) (bound q b2 set))
			#"bk_slot M K (p4c_uop f) -> pNat K -> ir_isSet B -> ir_isSet M -> x_reg B (p4c_ureg f) = v -> pNat v -> f = ir_fZext8 \/ f = ir_fTrunc8 -> p4f_seen Y p r tr K B M -> E. q E. b2 ((q = wr_lo v /\ x_word q) /\ ((x_reg b2 (p4c_ureg f) = q /\ ir_isSet b2) /\ p4f_seen Y p r tr (pAdd K bk_ten) b2 M))"
			(let* ((h (lambda (i) (sH 8 i)))
					(E `(Lsyl p4cB_unLo ,(h 7)))
					(sl `(mpbid (Lsyl p4t_slotE (Lsyl anr ,E)) ,(h 1)))
					(rv `(mEqTrd (Lsyl x_atCong (opsSym (Lsyl anl ,E))) ,(h 5)))
					(AB `(Lsyl p4_alByte (mpbird (Lsyl bNatCong ,rv) ,(h 6))))
					(ins `(mpbird (Lsyl p4_decZx8 ,sl) (iand (iand (La1i mEqId) (La1i mEqId)) (sylc x_putMove (La1i pZeroNat) (Lsyl anl ,AB)))))
					(isR2 (sApp 'a64f_bankSet (h 3) '(La1i (bkLc_natSet pZeroNat)) `(Lsyl bkLc_natSet (Lsyl anl ,AB))))
					(s1 (sApp 'p4t_advN ins `(Lsyl bkLc_natSet (sylc pAddNat ,(h 2) (La1i p4t_n3))) isR2 (h 4) (h 8)))
					(s2 (sApp 'p4t_pads sl (h 2) isR2 (h 4) '(La1i p4t_n3) '(La1i p4t_n7) '(La1i p4t_a37) '(La1i p4t_nopsE3) s1))
					(XW `(iand (Lsyl anl ,AB) (bkS_Tsyl3 ordTrans (Lsyl anl ,AB) (Lsyl anr ,AB) (La1i p4t_l864))))
					(u (lambda (p) (sUp 2 p))) (qE '(Lsyl anr anl))
					(body
						`(iand (iand (mEqTrd ,qE (Lsyl wrCode_loCong ,(u rv))) (mpbird (Lsyl bkK_wordC ,qE) ,(u XW)))
							(iand
								(iand
									(mEqTrd (Lsyl bkR_atCongM anr)
										(mEqTrd (Lsyl x_atCong ,(u `(Lsyl anl ,E))) (mEqTrd ,(sApp 'bankValue '(La1i pZeroNat) (u `(Lsyl anl ,AB))) (opsSym ,qE))))
									(La1i ir_setIsSet))
								(mpbird ,(sApp 'p4t_seenCongSM 'anr '(La1i mEqId)) ,(u s2))))))
				(with-dummies ()
					(sExps 8 `(Lmpd (Lsyl bkLc_natSet (Lsyl anl ,AB)) (!! eximd q (exp (Lmpd ,(sUp 1 isR2) (!! eximd b2 (exp ,body))))))))))
		(theorem F p4t_uopShl ((Y class) (p r f v set) (bound tr set) (M K B class) (bound q b2 set))
			#"bk_slot M K (p4c_uop f) -> pNat K -> ir_isSet B -> ir_isSet M -> x_reg B (p4c_ureg f) = v -> pNat v -> f = ir_fShl32 -> p4f_seen Y p r tr K B M -> E. q E. b2 ((q = a64_wrap (pMul v u100000000) /\ x_word q) /\ ((x_reg b2 (p4c_ureg f) = q /\ ir_isSet b2) /\ p4f_seen Y p r tr (pAdd K bk_ten) b2 M))"
			(let* ((h (lambda (i) (sH 8 i)))
					(E `(Lsyl p4cB_unShl ,(h 7)))
					(sl `(mpbid (Lsyl p4t_slotE (Lsyl anr ,E)) ,(h 1)))
					(rv `(mEqTrd (Lsyl x_atCong (opsSym (Lsyl anl ,E))) ,(h 5)))
					(XW `(Lsyl bkP3_wrapW (sylc pMulNat (mpbird (Lsyl bNatCong ,rv) ,(h 6)) (La1i tu100000000))))
					(nV `(Lsyl anl ,XW))
					(ins `(mpbird (Lsyl p4_decShl32 ,sl) (iand (iand (La1i mEqId) (La1i mEqId)) (Lsyl (n1f_arithV ,(bkM-nat 1) ,(bkM-lt 1 16)) ,nV))))
					(isR2
						(sApp 'a64f_bankSet (sApp 'a64f_bankSet (h 3) '(La1i (xi_natSet tu10)) '(La1i (xi_natSet pZeroNat)))
							'(La1i (bkLc_natSet p4t_n1)) `(Lsyl bkLc_natSet ,nV)))
					(s1 (sApp 'p4t_advN ins `(Lsyl bkLc_natSet (sylc pAddNat ,(h 2) (La1i p4t_n4))) isR2 (h 4) (h 8)))
					(s2 (sApp 'p4t_pads sl (h 2) isR2 (h 4) '(La1i p4t_n4) '(La1i p4t_n6) '(La1i p4t_a46) '(La1i p4t_nopsE4) s1))
					(u (lambda (p) (sUp 2 p))) (qE '(Lsyl anr anl))
					(body
						`(iand (iand (mEqTrd ,qE (Lsyl bkM_wrapCong (Lsyl Tmuleq1 ,(u rv)))) (mpbird (Lsyl bkK_wordC ,qE) ,(u XW)))
							(iand
								(iand
									(mEqTrd (Lsyl bkR_atCongM anr)
										(mEqTrd (Lsyl x_atCong ,(u `(Lsyl anl ,E))) (mEqTrd ,(sApp 'bankValue '(La1i p4t_n1) (u nV)) (opsSym ,qE))))
									(La1i ir_setIsSet))
								(mpbird ,(sApp 'p4t_seenCongSM 'anr '(La1i mEqId)) ,(u s2))))))
				(with-dummies ()
					(sExps 8 `(Lmpd (Lsyl bkLc_natSet ,nV) (!! eximd q (exp (Lmpd ,(sUp 1 isR2) (!! eximd b2 (exp ,body))))))))))
		(theorem F p4t_uopShr ((Y class) (p r f v set) (bound tr set) (M K B class) (bound q b2 set))
			#"bk_slot M K (p4c_uop f) -> pNat K -> ir_isSet B -> ir_isSet M -> x_reg B (p4c_ureg f) = v -> pNat v -> f = ir_fShr32 -> p4f_seen Y p r tr K B M -> word_below word_mod64 v -> E. q E. b2 ((word_div v u100000000 q /\ x_word q) /\ ((x_reg b2 (p4c_ureg f) = q /\ ir_isSet b2) /\ p4f_seen Y p r tr (pAdd K bk_ten) b2 M))"
			(let* ((h (lambda (i) (sH 9 i)))
					(E `(Lsyl p4cB_unShr ,(h 7)))
					(sl `(mpbid (Lsyl p4t_slotE (Lsyl anr ,E)) ,(h 1)))
					(rv `(mEqTrd (Lsyl x_atCong (opsSym (Lsyl anl ,E))) ,(h 5)))
					(nq '(cv_natW (Lsyl anlr anr)))
					(ins
						`(Lsyl p4f_old
							,(sApp 'p4t_shrD (sUp 2 sl) '(La1i p4t_n20) '(La1i p4t_l20) (sApp 'p4t_divX (sUp 2 rv) 'anr))))
					(isR2
						(sApp 'a64f_bankSet (sApp 'a64f_bankSet (sUp 2 (h 3)) '(La1i (xi_natSet tu10)) '(La1i (xi_natSet pZeroNat)))
							'(La1i (bkLc_natSet p4t_n1)) `(Lsyl bkLc_natSet ,(sUp 1 nq))))
					(s1 (sApp 'p4t_advN ins `(Lsyl bkLc_natSet (sylc pAddNat ,(sUp 2 (h 2)) (La1i p4t_n4))) isR2 (sUp 2 (h 4)) (sUp 2 (h 8))))
					(s2 (sApp 'p4t_pads (sUp 2 sl) (sUp 2 (h 2)) isR2 (sUp 2 (h 4)) '(La1i p4t_n4) '(La1i p4t_n6) '(La1i p4t_a46) '(La1i p4t_nopsE4) s1))
					(body
						`(iand (iand ,(sUp 2 '(Lsyl anr anr)) (Lsyl bkP3_w64W (sylib word_W64 ,(sUp 2 '(Lsyl anlr anr)))))
							(iand
								(iand
									(mEqTrd (Lsyl bkR_atCongM anr)
										(mEqTrd (Lsyl x_atCong ,(sUp 3 `(Lsyl anl ,E))) ,(sApp 'bankValue '(La1i p4t_n1) (sUp 2 nq))))
									(La1i ir_setIsSet))
								(mpbird ,(sApp 'p4t_seenCongSM 'anr '(La1i mEqId)) ,(sUp 1 s2))))))
				(with-dummies ()
					(sExps 9
						`(Lmpd (Lsyl cv_shrEx (sylibr word_W64 ,(h 9)))
							(!! eximd q
								(exp
									(Lmpd ,(sApp 'p4t_divW nq '(Lsyl anr anr))
										,(sElim '(t) `(Lmpd ,isR2 (!! eximd b2 (exp ,body))))))))))))
		# The operation slot with the source result of the conversion
		(theorem F p4t_uop ((Y class) (p r f v set) (bound tr set) (P class) (w set) (M K B class) (bound q b2 set))
			#"bk_slot M K (p4c_uop f) -> pNat K -> ir_isSet B -> ir_isSet M -> x_reg B (p4c_ureg f) = v -> pNat v -> p4cS_uTy f v -> p4f_seen Y p r tr K B M -> E. q E. b2 ((p4cS_uRes P f v w q /\ x_word q) /\ ((x_reg b2 (p4c_ureg f) = q /\ ir_isSet b2) /\ p4f_seen Y p r tr (pAdd K bk_ten) b2 M))"
			(let* ((h (lambda (D i) (if (= D 0) (sH 8 i) `(Lsyl ,(sH 8 i) ,(mm1-apply-variadic p4t-p (p4t-ls D))))))
					(args (lambda (D) (map (lambda (i) (h D i)) '(1 2 3 4 5 6))))
					(arm (lambda (call conv)
						`(Lmpd ,call (!! eximd q (!! eximd b2 (exp (iand (iand ,conv (Lsyl anlr anr)) (Lsyl anr anr))))))))
					(wb '(Lsyl anr (Lsyl anr anll)))
					(xq '(Lsyl anl (Lsyl anlr anr))))
				(with-dummies ()
					(sExps 8
						`(Lmpd ,(sH 8 7)
							(eord
								(exp ,(arm (apply sApp `(p4t_uopLo ,@(args 1) (orld (Lsyl anl anr)) ,(h 1 8)))
									'(sylc p4cS_uZext (Lsyl anr anl) (Lsyl anll anr))))
								(exp
									(Lmpd (Lsyl anl anr)
										(eord
											(eord
												(exp ,(arm (apply sApp `(p4t_uopShr ,@(args 2) anr ,(h 2 8) (Lsyl anr (Lsyl anr anl))))
													(sApp 'p4cS_uShr `(iand (Lsyl anr anl) ,wb) xq '(iand (iand (La1i mEqId) (La1i mEqId)) (Lsyl anll anr)))))
												(exp ,(arm (apply sApp `(p4t_uopShl ,@(args 2) anr ,(h 2 8)))
													(sApp 'p4cS_uShl `(iand (Lsyl anr anl) ,wb) xq '(Lsyl anll anr)))))
											(exp ,(arm (apply sApp `(p4t_uopLo ,@(args 2) (orrd anr) ,(h 2 8)))
												`(sylc p4cS_uTrunc (iand (Lsyl anr anl) ,wb) (Lsyl anll anr)))))))))))))
		# Template of a conversion: its native segment of 3 slots, with the result `q` of the source operation
		(theorem F p4t_segUn ((L D Y class) (p r set) (bound tr set) (j M T b m v w set) (bound f x k q b2 m2 set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f (ir_l1 x) k -> p4c_unary f -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) x) v -> p4cS_uTy f v -> pNat v -> pNat (p4c_xa L (bk_en L j M T) x) /\ paLT (p4c_xa L (bk_en L j M T) x) u80000000 -> paLT (bk_en L j M T) (bk_ncells (p4_old D)) -> E. q E. b2 E. m2 ((p4cS_uRes (bk_prog L) f v w q /\ x_word q) /\ (a64_wr m (p4c_ca L (bk_en L j M T)) q m2 /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T (Tb1 u1))) b2 m2))"
			(let* ((h (lambda (D i) (if (= D 0) (sH 13 i) `(Lsyl ,(sH 13 i) ,(mm1-apply-variadic p4t-p (p4t-ls D))))))
					(lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
					(src (lambda (D) `(Lsyl anl ,(h D 1))))
					(ND (lambda (D) `(iand ,(h D 5) ,(h D 6))))
					(LT (lambda (D k) `(mpbird (Lsyl ordLtCongR (Lsyl p4cB_unSize ,(ND D))) (La1i ,k))))
					(SL (lambda (D n k mem C) (sApp 'p4t_slotQ (h D 1) mem (h D 2) (h D 3) (h D 4) `(La1i ,n) (LT D k) `(sylc p4cB_unIns ,(ND D) ,C))))
					(C0 '(orld (orld (iand (La1i mEqId) (La1i mEqId)))))
					(C1 '(orld (orrd (iand (La1i mEqId) (La1i mEqId)))))
					(C2 '(orrd (iand (La1i mEqId) (La1i mEqId))))
					(low '(La1i p4cB_unLow)) (nG '(Lsyl anl (La1i p4cB_unLow)))
					(sl0 (SL 0 'pZeroNat 'p4t_l03 (h 0 7) C0))
					(L0 `(Lsyl p4f_old ,(sApp 'p4t_loadD sl0 low `(Lsyl anl ,(h 0 12)) `(Lsyl anr ,(h 0 12)) (h 0 11) (h 0 9))))
					(isB1 (sApp 'a64f_bankSet '(La1i ir_setIsSet) `(Lsyl bkLc_natSet ,nG) `(Lsyl bkLc_natSet ,(h 0 11))))
					(W1 (sApp 'p4t_walk (src 0) (h 0 2) (h 0 3) (h 0 4) '(La1i pZeroNat) (LT 0 'p4t_l03) '(La1i p4t_s01) L0 sl0
						'(La1i p4t_n8) '(La1i p4t_n2) '(La1i p4t_a82) '(La1i p4t_nopsAbs) isB1 '(La1i ir_setIsSet) (h 0 8)))
					(nK1 (lambda (D) (sApp 'p4t_idxNatQ (src D) (h D 2) (h D 3) (h D 4) '(La1i p4t_n1) (LT D 'p4t_l13))))
					(OP (sApp 'p4t_uop (SL 0 'p4t_n1 'p4t_l13 (h 0 7) C1) `(Lsyl bk_addrNat ,(nK1 0)) isB1 '(La1i ir_setIsSet)
						(sApp 'bankValue nG (h 0 11)) (h 0 11) (h 0 10) W1))
					(NX1 `(mEqTrd ,(sApp 'p4t_nextSlot (src 1) (h 1 2) (h 1 3) (h 1 4) '(La1i p4t_n1) (nK1 1)) (Lsyl bkL_addrCong (Lsyl p4cLc_k_idx_4 (La1i p4t_s12)))))
					(S2 `(mpbid (Lsyl p4t_seenCongP ,NX1) ,(lv 1 1 'anr 'anr)))
					(CA (lambda (D) (sApp 'p4cK_caLt (h D 1) '(La1i bkS_enNat) (h D 13))))
					(WR (lambda (D) (sApp 'p4t_storeW (h D 1) (h D 7) '(La1i bkS_enNat) (h D 13) (lv D 1 'anl 'anr))))
					(WRm `(mpbird (Lsyl p4t_cWr3 ,(lv 2 2)) ,(WR 2)))
					(mem2 (sApp 'p4c_wrMem (h 2 7) WRm `(Lsyl anl ,(CA 2)) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))
					(WRr `(mpbird (Lsyl bkS_fwrCongX ,(lv 2 1 'anr 'anl 'anl)) ,WRm))
					(ST `(Lsyl p4f_old ,(sApp 'p4t_storeD (SL 2 'p4t_n2 'p4t_l23 (h 2 7) C2) low `(Lsyl anl ,(CA 2)) `(Lsyl anr ,(CA 2)) WRr)))
					(W2 (sApp 'p4t_walk (src 2) (h 2 2) (h 2 3) (h 2 4) '(La1i p4t_n2) (LT 2 'p4t_l23) '(La1i p4t_s23) ST (SL 2 'p4t_n2 'p4t_l23 mem2 C2)
						'(La1i p4t_n8) '(La1i p4t_n2) '(La1i p4t_a82) '(La1i p4t_nopsAbs) '(La1i ir_setIsSet) '(La1i ir_setIsSet) (sUp 1 S2))))
				(with-dummies (aux1)
					(sExps 13
						`(Lmpd ,OP
							(!! eximd q (!! eximd b2
								(exp
									(Lmpd (Lsyl bytes_materialize (Lsyl anl (Lsyl anl (Lsyl anl ,(WR 1)))))
										(!! eximd m2 (exp (iand ,(lv 2 1 'anl) (iand ,WRm ,W2)))))))))))))
		(theorem F p4t_unLook ((L D class) (c0 set) (J M T class) (g w s m f x set) (bound v set))
			#"p4c_here L D c0 J M T g w s m -> (f = ir_fZext8 /\ p4c_arg L J M T x (ir_tWord ir_w8)) \/ ((f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fTrunc8) /\ p4c_arg L J M T x (ir_tWord ir_w64)) -> E. v (ir_look g x v /\ ((p4cS_uTy f v /\ pNat v) /\ a64_rd m (p4c_xa L (bk_en L J M T) x) v))"
			(let ((one (lambda (dir wthm encset)
						(let ((WB `(Lsyl ,wthm (Lsyl anl (Lsyl anr anr)))))
							`(exp
								(Lmpd ,(sApp 'p4c_hereArg `(Lsyl ,(sH 2 1) anl) '(Lsyl anr anr))
									(!! eximd v
										(exp
											(iand (Lsyl anl anr)
												(iand (iand (,dir (iand (Lsyl anl (Lsyl anr anl)) ,WB)) (Lsyl indNatCv (Lsyl anl ,WB)))
													(mpbid (bkM_rdD sem_ceqidd sem_ceqidd (La1i (p4cS_encWord ,encset))) (Lsyl anr (Lsyl anr anr)))))))))))))
				(with-dummies ()
					(sExps 2 `(Lmpd ,(sH 2 2) (eord ,(one 'orld 'p4cS_fvalW8 'ir_catS1) ,(one 'orrd 'p4cS_fvalW64 'ir_catS2)))))))
		# Past a conversion, with the source successor's `g2`
		(theorem F p4t_advUn ((L D class) (c0 J M T g w s m f x k v m2 g2 set) (bound c y0 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f (ir_l1 x) k -> p4c_unary f -> ir_look g x v -> fer_op word_V (bk_prog L) f (ir_l2 v w) c -> p4cS_uVal (bk_prog L) f c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> zOp c g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let* ((u (lambda (k) (sUp 2 (sH 12 k))))
					(nd `(mEqTrd ,(u 6) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym (Lsyl anr anl)) (La1i mEqId))))))
					(OK (sApp 'p4cS_fokN `(Lsyl anl ,(u 1)) (u 2) (u 3) (u 4) nd `(Lsyl p4cS_funNew ,(u 7))))
					(base (lambda (p) `(Lsyl ,p ,(sH 5 1))))
					(STEP
						`(!! iald z9 (!! iald n9 (!! iald t9
							,(sExps 5
								(sApp '(p4cB_node1 ir_setIsSet) (base (u 9)) (sH 5 2) (sH 5 3) (base (u 8)) `(mEqTrd ,(sH 5 4) ,(base (u 6))) (sH 5 5)))))))
					(V '(sylc p4cS_valWd (Lsyl anr anr) (Lsyl (orim anr anr) (Lsyl anl anr))))
					(YV
						`(Lsyl (!! iex y0)
							(iand (sylc (!! p4cS_fresN h1) ,nd (Lsyl (orim Lid orl) (Lsyl anl anr)))
								(iand (Lsyl anl ,V) (mpbird (Lsyl bkS_fwrCongX (Lsyl anr ,V)) ,(u 11)))))))
				(with-dummies (aux1 aux2 aux3)
					(sExps 12
						`(Lmpd (La1i ir_catL1S)
							,(sElim '(a9) `(Lmpd ,(sUp 1 (sH 12 10)) ,(sElim '(y0) (sApp 'p4t_advX (u 1) (u 3) (u 4) (u 5) nd `(Lsyl anl ,OK) STEP (u 12) YV)))))))))
		(theorem F p4t_fnextOp1 ((L J class) (M T f x k set))
			#"word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_op f (ir_l1 x) k -> bk_node L J (bk_fwM M T) (bk_fwT T) = k"
			(with-dummies ()
				(sExps 3
					`(Lmpd (La1i ir_catL1S)
						,(sElim '(a9)
							(sApp 'p4t_fnextOpS (sUp 1 (sH 3 1)) (sUp 1 (sH 3 2))
								`(mEqTrd ,(sUp 1 (sH 3 3)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (opsSym anr) (La1i mEqId)))))))))))
		# Template of a conversion: the node step
		(theorem F p4t_stepUn
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f x k c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f (ir_l1 x) k -> p4c_unary f -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T (Tb1 u1)) -> p4t_goal L D c0 Y p r tr o"
			(let* ((h (lambda (D i) (if (= D 0) (sH 13 i) `(Lsyl ,(sH 13 i) ,(mm1-apply-variadic p4t-p (p4t-ls D))))))
					(lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
					(FOK (lambda (D) (sApp 'p4cB_unFok `(Lsyl anl ,(h D 1)) (h D 2) (h D 3) (h D 4) `(iand ,(h D 8) ,(h D 9)))))
					(LOOK (sApp 'p4t_unLook (h 0 7) `(Lsyl anr ,(FOK 0))))
					(enLt (lambda (D) `(sylc bkK_asym (La1i bkS_enNat) (Lsyl anl ,(FOK D)))))
					(XAc (lambda (D) (sApp 'p4cK_xaLt (sUp 1 (h D 1)) '(Lsyl anr anr) (sUp 1 (enLt D)))))
					(XA (lambda (D) `(Lmpd (Lsyl anr ,(FOK D)) (eord (exp ,(XAc D)) (exp ,(XAc D))))))
					(ENC (lambda (D) (sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) `(Lsyl anl ,(FOK D)))))
					(SEG (sApp 'p4t_segUn (h 1 1) (h 1 2) (h 1 3) (h 1 4) (h 1 8) (h 1 9) (h 1 6) (h 1 5) (lv 1 1 'anr 'anr) (lv 1 1 'anr 'anl 'anl)
						(lv 1 1 'anr 'anl 'anr) (XA 1) (ENC 1)))
					(ROP (sApp '(p4t_rOp1 ir_setIsSet) (lv 4 3 'anr 'anl) (lv 4 4 'anl 'anl) (lv 4 4 'anl 'anr) (lv 4 1 'anl)
						`(mEqTrd ,(lv 4 4 'anr 'anl) ,(h 4 8)) (lv 4 4 'anr 'anr)))
					(WRc `(mpbird (Lsyl bkS_fwrCongX ,(lv 5 3 'anl)) ,(lv 5 2 'anr 'anl)))
					(NEXT (sApp 'p4t_advUn (h 5 1) (h 5 2) (h 5 3) (h 5 4) (h 5 7) (h 5 8) (h 5 9) (lv 5 1 'anl) (lv 5 3 'anr 'anl)
						(lv 5 3 'anr 'anr) WRc (lv 5 5 'anl 'anl 'anl)))
					(mem2 (sApp 'p4c_wrMem (h 6 6) (lv 6 2 'anr 'anl) `(Lsyl anl ,(sApp 'p4cK_caLt (h 6 1) '(La1i bkS_enNat) (ENC 6)))
						'(La1i (ax_mp bkS_enNat p4cP2_caNlt))))
					(FIN (sApp 'p4t_finStep (h 6 1) (h 6 2) (h 6 3) (h 6 4) `(orld (Lsyl p4cB_unOp ,(h 6 8))) `(Lsyl p4cB_unSize (iand ,(h 6 8) ,(h 6 9)))
						(lv 6 2 'anr 'anr) '(La1i ir_setIsSet) mem2 (lv 6 6) (lv 6 4 'anl 'anl) (lv 6 4 'anl 'anr) (lv 6 5 'anl 'anl 'anr)
						(sApp 'p4t_fnextOp1 (h 6 3) (h 6 4) (h 6 8)) (h 6 11) (lv 6 5 'anr) (lv 6 5 'anl 'anr) (h 6 10) (h 6 12) (h 6 13))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(sExps 13
						`(Lmpd ,LOOK
							,(sElim '(v)
								`(Lmpd ,SEG
									,(sElim '(q b2 m2)
										`(Lmpd ,(lv 2 2 'anl 'anl)
											,(sElim '(c9)
												`(Lmpd (Lsyl p4t_hereState ,(h 3 7))
													,(sElim '(z n t)
														`(Lmpd ,ROP ,(sElim '(g2 s2) `(Lmpd ,NEXT ,(sElim '(s3) FIN))))))))))))))))))
