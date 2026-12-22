# Forward run of the templates of `load8` and `load64`
(define-library (e2e forward load8)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (e2e forward heap8) F) heap8:)
		(only (model amd64 mem sem) bkM-lt bkM-nat bkM-suc)
		(only (backend amd64 block dcell) sApp sElim sExps sH sUp))
	(export F)
	(begin
		(define F (unit "e2e/forward/load8"))
		(import-unit F heap8:F)
		(theorem F p4t_ltLe ((A B C class)) #"pNat A -> paLT A B -> paLT B C \/ B = C -> paLT A C"
			'(exp (exp (Lmpd anr (eord (exp (bkS_Tsyl3 ordTrans (Lsyl anll anl) (Lsyl anlr anl) anr))
				(exp (mpbid (Lsyl ordLtCongR anr) (Lsyl anlr anl))))))))
		(theorem F p4t_haAdd ((L D R E class))
			#"pNat E -> pAdd (p4c_ha L D R) E = x_addr (pAdd (p4_hstart (p4c_total L) D R) E)"
			'(Daddass (La1i tu400000) (La1i p4cH_hstartNat) Lid))
		(theorem F p4t_hzN ((L D class) (i set))
			#"p4c_ok L D -> word_below (p4_nh D) i -> pNat (pAdd (p4_hstart (p4c_total L) D i) (p4_hlen D i))"
			(sExps 2 `(sylc pAddNat (La1i p4cH_hstartNat) (Lsyl anl (sylc p4cH_lenWord ,(sH 2 1) ,(sH 2 2))))))
		(theorem F p4t_hLt1 ((L D class) (i e set))
			#"word_below (p4_hlen D i) e -> pNat (pAdd (p4_hstart (p4c_total L) D i) e) /\ paLT (pAdd (p4_hstart (p4c_total L) D i) e) (pAdd (p4_hstart (p4c_total L) D i) (p4_hlen D i))"
			(let ((ne '(Lsyl indNatCv anl)))
				`(iand (sylc pAddNat (La1i p4cH_hstartNat) ,ne) ,(sApp 'wrW_ltAddL ne '(La1i p4cH_hstartNat) 'anr))))
		(theorem F p4t_hinN ((L D class) (w m set) (bound i e t set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) i -> word_below (p4_hlen D i) e -> paLT (pAdd (p4_hstart (p4c_total L) D i) e) (x_len m)"
			(let* ((h (lambda (k) (sH 4 k)))
					(LT1 `(Lsyl p4t_hLt1 ,(h 4)))
					(MATCH `(Lmpd ,(h 3) (Lsyl (!! eal i) ,(h 2))))
					(BYTES `(Lsyl anl (Lsyl anl (Lsyl anl ,MATCH))))
					(FITS `(Lsyl anr (Lsyl anl (Lsyl anl ,MATCH))))
					(LE `(mpbid (oreqd (Lsyl ordLtCongR (Lsyl anr anr)) (Lsyl Teqeq2 (Lsyl anr anr)))
						(sylc bkL_addLe ,(sUp 1 (sApp 'p4t_hzN (h 1) (h 3))) (Lsyl indNatCv (Lsyl anl anr)))))
					(LTN `(Lmpd ,FITS ,(sElim '(t) (sApp 'p4t_ltLe (sUp 1 `(Lsyl anl ,LT1)) (sUp 1 `(Lsyl anr ,LT1)) LE)))))
				(with-dummies (aux1 aux2)
					(sExps 4 `(mpbird (Lsyl ordLtCongR (Lsyl x_seqLength ,BYTES)) ,LTN)))))
		# A heap octet is mapped
		(theorem F p4t_fetchH ((L D class) (w m set) (bound i e set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) i -> word_below (p4_hlen D i) e -> x_fetch m (pAdd (p4c_ha L D i) e)"
			(let* ((h (lambda (k) (sH 4 k)))
					(ne `(Lsyl indNatCv (Lsyl anl ,(h 4))))
					(nS `(sylc pAddNat (La1i p4cH_hstartNat) ,ne))
					(OCT `(Lsyl fem_hbOct ,(sApp 'p4cM_memsLoad (h 2) (h 3) (h 4)))))
				(with-dummies (aux1)
					(sExps 4
						`(iand (iand (mpbird (Lsyl bkK_k_x_rx_1 (Lsyl p4t_haAdd ,ne)) (sylc x_mapped ,nS ,(sApp 'p4t_hinN (h 1) (h 2) (h 3) (h 4))))
							(Lsyl anl ,OCT)) (Lsyl anr ,OCT))))))
		(theorem F p4t_dirWb ((L D J M T X class) (i set)) #"p4c_direct L D J M T X i -> word_below (p4_nh D) i"
			(with-dummies (aux1 aux2) 'anl))
		# The 8 octets at an address in the bound are mapped
		(theorem F p4t_fetchJ ((L D J class) (w m va set) (bound i e k set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) i -> word_below (p4_lim64 (p4_hlen D i)) va -> pNat J -> paLT J u8 -> x_fetchAt m (pAdd (p4c_ha L D i) va) J"
			(let* ((h (lambda (d k) (sUp d (sH 6 k)))) (nv (lambda (d) `(Lsyl indNatCv (Lsyl anl ,(h d 4)))))
					(nvj (lambda (d) `(sylc pAddNat ,(nv d) ,(h d 5))))
					(ok (sApp 'p4Q_okMk 'anr `(sylc p4cH_lenWord ,(h 1 1) ,(h 1 3)) (nv 1) `(Lsyl anr ,(h 1 4)) '(La1i mEqId))))
				(with-dummies ()
					(sExps 6
						`(Lmpd (La1i (!! p4Q_num8 k))
							,(sElim '(k)
								`(!! opsUseNat e ,(nvj 1)
									(mpbird
										(Lsyl bkK_k_x_fetch_1
											(mEqTrd (Daddass (La1i p4cH_haNat) ,(nv 2) ,(h 2 5)) (Lsyl Taddeq2 (opsSym (Lsyl anr anr)))))
										,(sApp 'p4t_fetchH (h 2 1) (h 2 2) (h 2 3)
											`(mpbird (Lsyl fer_belowEq (Lsyl anr anr)) (iand ,(nvj 2) ,(sUp 1 (sApp 'p4Q_okLt ok (h 1 5) (h 1 6))))))))))))))
		(theorem F p4t_rdEx ((L D class) (w m va set) (bound i r e k set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) i -> word_below (p4_lim64 (p4_hlen D i)) va -> E. r a64_rd m (pAdd (p4c_ha L D i) va) r"
			(let* ((f (lambda (j) (sApp '(!! p4t_fetchJ i e k) (sH 4 1) (sH 4 2) (sH 4 3) (sH 4 4) `(La1i ,(bkM-nat j)) `(La1i ,(bkM-lt j 8)))))
					(f4 (lambda (j) `(iand (iand (iand ,(f j) ,(f (+ j 1))) ,(f (+ j 2))) ,(f (+ j 3)))))
					(rd `(iand (iand ,(f4 0) ,(f4 4)) (La1i mEqId))))
				(with-dummies ()
					(sExps 4
						`(Lmpd (Lsyl bkLc_natSet (Lsyl anl (Lsyl bkM_rdWord ,rd)))
							(!! eximd r (exp (mpbird (bkM_rdD (La1i mEqId) (La1i mEqId) anr) ,(sUp 1 rd)))))))))
		# Memory `M` holds the result `X` of the load `F` at address `A`
		(def F local p4t_ldAt ((F M A X class)) wff
			#"F = ir_fLoad8 /\ (x_fetchAt M A mz /\ X = x_codeAt M A mz) \/ F = ir_fLoad64 /\ a64_rd M A X")
		(theorem F p4t_ldAtC ((F M A B X class)) #"A = B -> (p4t_ldAt F M A X <-> p4t_ldAt F M B X)"
			'(oreqd (aneq2d (aneqd (bkM_fetchAtD (La1i mEqId) Lid) (Lsyl Teqeq2 (bkM_codeD (La1i mEqId) Lid))))
				(aneq2d (bkM_rdD (La1i mEqId) Lid (La1i mEqId)))))
		(theorem F p4t_ldVal ((L D class) (f w m set) (bound i va r set))
			#"p4c_ok L D -> p4c_mems L D w m -> word_below (p4_nh D) i -> p4c_load f -> word_below (p4c_lim f (p4_hlen D i)) va -> E. r (p4t_ldAt f m (pAdd (p4c_ha L D i) va) r /\ (x_word r /\ p4c_loaded (bk_prog L) f va r w))"
			(let* ((h (lambda (d k) (sUp d (sH 5 k)))) (nv (lambda (d) `(Lsyl indNatCv (Lsyl anl ,(h d 5)))))
					(f= (lambda (d) (sUp (- d 1) 'anr)))
					(bd (lambda (d lim) `(mpbid (aneq2d (Lsyl ordLtCongR (Lsyl ,lim ,(f= d)))) ,(h d 5))))
					(bd8 (lambda (d) (bd d 'p4t_ldLim8))) (bd64 (lambda (d) (bd d 'p4t_ldLim64)))
					(a0 (lambda (d) `(Dadd02 (sylc pAddNat (La1i p4cH_haNat) ,(nv d)))))
					(at (lambda (d) `(mpbird (Lsyl bkK_k_x_fetch_1 ,(a0 d)) ,(sApp 'p4t_fetchH (h d 1) (h d 2) (h d 3) (bd8 d)))))
					(nx (lambda (d) `(Lsyl anlr ,(at d)))))
				(with-dummies (aux1 aux2)
					(sExps 5
						`(Lmpd ,(h 0 4)
							(eord
								(exp
									(Lmpd (Lsyl bkLc_natSet ,(nx 1))
										(!! eximd r
											(exp
												(iand (mpbird (Lsyl p4t_ldK8 ,(f= 2)) (iand ,(at 2) anr))
													(iand
														(mpbird (Lsyl hWordCong anr) (iand ,(nx 2) ,(sApp 'ordTrans (nx 2) `(Lsyl anr ,(at 2)) '(La1i p4t_l864))))
														(orld
															(iand ,(f= 2)
																(mpbird (Lsyl fem_hbCongB (mEqTrd anr (Lsyl wrW_byteCong ,(a0 2))))
																	,(sApp 'p4cM_memsLoad (h 2 2) (h 2 3) (bd8 2)))))))))))
								(exp
									(Lmpd ,(sApp 'p4t_rdEx (h 1 1) (h 1 2) (h 1 3) (bd64 1))
										(!! eximd r
											(exp
												(iand (mpbird (Lsyl p4t_ldK64 ,(f= 2)) anr)
													(iand (Lsyl bkM_rdWord anr)
														(orrd
															(iand ,(f= 2)
																(iand (Lsyl bkM_rdWord anr)
																	,(sApp 'p4cM_memsLoad64 (h 2 1) (h 2 2) (h 2 3) (nv 2) `(Lsyl anr ,(bd64 2)) 'anr))))))))))))))))
		(theorem F p4t_nopsE ((A B J class)) #"A = B -> (p4t_nops A J <-> p4t_nops B J)"
			(with-dummies (aux1) '(aleqd (imeq2d (imeq2d (imeq2d (Lsyl Teqeq1 bkK_k_x_at_0)))))))
		(theorem F p4t_ldOp8 ((f set)) #"f = ir_fLoad8 -> p4c_ldOp f = p4_eLoad8" '(Lsyl wr_iteF (Lsyl p4c_wide8 orl)))
		(theorem F p4t_ldOp64 ((f set)) #"f = ir_fLoad64 -> p4c_ldOp f = p4_eLoad64" '(Lsyl wr_iteT orl))
		(theorem F p4t_ldNops ((f set)) #"p4c_load f -> p4t_nops (p4c_ldOp f) u4"
			(let ((one (lambda (op) `(mpbird (Lsyl p4t_nopsE ,op) (La1i p4t_nopsE4)))))
				`(eori ,(one 'p4t_ldOp8) ,(one 'p4t_ldOp64))))
		(theorem F p4t_ldIns ((m f b set) (P class) (bound r x set))
			#"bk_slot m P (p4c_ldOp f) -> p4c_load f -> p4t_ldAt f m (p4_idx b) r -> x_word r -> p4_ins m P b (pAdd P u4) (x_put b x_rax r) m"
			(let* ((h (lambda (k) (sUp 1 (sH 4 k))))
					(put `(sylc x_putMove (La1i pZeroNat) (Lsyl anl ,(h 4))))
					(one (lambda (dec op at eff)
							`(exp
								(mpbird (Lsyl ,dec (mpbid (Lsyl p4t_slotE (Lsyl ,op anr)) ,(h 1)))
									(iand (iand (La1i mEqId) (La1i mEqId)) ,(eff `(mpbid (Lsyl ,at anr) ,(h 3)))))))))
				(with-dummies ()
					(sExps 4
						`(Lmpd ,(sH 4 2)
							(eord
								,(one 'p4_decLoad8 'p4t_ldOp8 'p4t_ldK8
									(lambda (at) `(iand (Lsyl anl ,at) (mpbid (bkM_effD (La1i mEqId) (La1i mEqId) (La1i mEqId) (Lsyl anr ,at)) ,put))))
								,(one 'p4_decLoad64 'p4t_ldOp64 'p4t_ldK64
									(lambda (at)
										`(Lmpd (Lsyl bkLc_natSet (Lsyl anl ,(h 4)))
											(!! eximd x
												(exp
													(iand (mpbird (bkM_rdD (La1i mEqId) (La1i mEqId) anr) (Lsyl ,at anl))
														(mpbird (bkM_effD (La1i mEqId) (La1i mEqId) (La1i mEqId) anr) (Lsyl ,put anl))))))))))))))
		# Phases 16 and 17 of a passed load: the result goes to the frame cell of the node
		(theorem F p4t_segLd ((L D Y class) (p r set) (bound tr set) (j M T b m f a k x y set) (bound i va v b2 m2 set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f a k -> p4c_load f -> a = ir_l2 x y -> p4c_direct L D j M T x i -> p4c_mem L D m -> p4t_ldAt f m (pAdd (p4c_ha L D i) va) v -> x_word v -> word_below (p4_hlen D i) va -> x_reg b x_rdx = p4c_ha L D i -> x_reg b x_rcx = va -> ir_isSet b -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T u10)) b m -> paLT (bk_en L j M T) (bk_ncells (p4_old D)) -> E. b2 E. m2 ((a64_wr m (p4c_ca L (bk_en L j M T)) v m2 /\ p4c_mem L D m2) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T (Tb0 (Tb1 u4)))) b2 m2)"
			(let* ((H (lambda (d i) (sUp d (sH 17 i))))
					(src (lambda (d) `(Lsyl anl ,(H d 1))))
					(LT (lambda (d n) `(mpbird (Lsyl ordLtCongR ,(sApp 'p4c_sizeLoad (H d 5) (H d 6))) (La1i ,(bkM-lt n 18)))))
					(c16 '(orld (orrd (iand (La1i mEqId) (La1i mEqId)))))
					(c17 '(orrd (iand (La1i mEqId) (La1i mEqId))))
					(INS (lambda (d c) `(Lsyl orr ,(sApp 'p4cI_insLoad (H d 5) (H d 6) (H d 7) (H d 8) c))))
					(SL (lambda (d n c mem) (sApp 'p4t_slotQ (H d 1) mem (H d 2) (H d 3) (H d 4) `(La1i ,(bkM-nat n)) (LT d n) (INS d c))))
					(wb (lambda (d) `(Lsyl p4t_dirWb ,(H d 8))))
					(nv (lambda (d) `(Lsyl indNatCv (Lsyl anl ,(H d 12)))))
					(na '(La1i p4cH_haNat))
					(nZ (lambda (d) `(Lsyl anl (sylc p4cH_lenWord ,(H d 1) ,(wb d)))))
					(nS (lambda (d) `(sylc pAddNat ,na ,(nv d))))
					(IDX (lambda (d)
						`(mEqTrd (Lsyl bkM_wrapCong (mEqTrd (Lsyl Taddeq1 ,(H d 13)) (Lsyl Taddeq2 ,(H d 14))))
							(sylc bkM_wrapId ,(nS d)
								,(sApp 'ordTrans (nS d) (sApp 'wrW_ltAddL (nv d) na `(Lsyl anr ,(H d 12)))
									(sApp 'ordTrans `(sylc pAddNat ,na ,(nZ d)) `(sylc p4cH_end ,(H d 1) ,(wb d))
										`(La1i ,(bkM-lt 2147483648 18446744073709551616))))))))
					(nV (lambda (d) `(Lsyl anl ,(H d 11))))
					(isB1 (lambda (d) (sApp 'a64f_bankSet (H d 15) '(La1i (bkLc_natSet pZeroNat)) `(Lsyl bkLc_natSet ,(nV d)))))
					(sl16 (lambda (d) (SL d 16 c16 (H d 9))))
					(R16 (lambda (d) (sApp 'p4t_ldIns (sl16 d) (H d 6) `(mpbird (Lsyl p4t_ldAtC ,(IDX d)) ,(H d 10)) (H d 11))))
					(W16 (lambda (d)
						(sApp 'p4t_walk (src d) (H d 2) (H d 3) (H d 4) `(La1i ,(bkM-nat 16)) (LT d 16) `(La1i ,(bkM-suc 16)) (R16 d) (sl16 d)
							'(La1i p4t_n4) '(La1i p4t_n6) '(La1i p4t_a46) `(Lsyl p4t_ldNops ,(H d 6)) (isB1 d) '(La1i ir_setIsSet) (H d 16))))
					(CA (lambda (d) (sApp 'p4cK_caLt (H d 1) '(La1i bkS_enNat) (H d 17))))
					(WR (lambda (d) (sApp 'p4t_storeW (H d 1) (H d 9) '(La1i bkS_enNat) (H d 17) (H d 11))))
					(WRm `(mpbird (Lsyl p4t_cWr3 anr) ,(WR 2)))
					(WRr `(mpbird (Lsyl bkS_fwrCongX ,(sApp 'bankValue '(La1i pZeroNat) (nV 2))) ,WRm))
					(ST `(Lsyl p4f_old ,(sApp 'p4t_storeD (SL 2 17 c17 (H 2 9)) `(La1i (iani pZeroNat ,(bkM-lt 0 8))) `(Lsyl anl ,(CA 2)) `(Lsyl anr ,(CA 2)) WRr)))
					(mem2 (sApp 'p4c_wrMem (H 2 9) WRm `(Lsyl anl ,(CA 2)) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))
					(W17 (sApp 'p4t_walk (src 2) (H 2 2) (H 2 3) (H 2 4) `(La1i ,(bkM-nat 17)) (LT 2 17) `(La1i ,(bkM-suc 17)) ST (SL 2 17 c17 mem2)
						'(La1i p4t_n8) '(La1i p4t_n2) '(La1i p4t_a82) '(La1i p4t_nopsAbs) (isB1 2) '(La1i ir_setIsSet) (W16 2))))
				(with-dummies (aux1 aux2)
					(sExps 17
						`(Lmpd ,(isB1 0)
							(!! eximd b2
								(exp
									(Lmpd (Lsyl bytes_materialize (Lsyl anl (Lsyl anl (Lsyl anl ,(WR 1)))))
										(!! eximd m2
											(exp
												(iand (iand ,WRm ,mem2)
													(mpbird ,(sApp 'p4t_seenCongSM '(Lsyl anr anl) '(La1i mEqId)) ,W17))))))))))))
		# The value `B` of the native heap is the result of the source load `g`
		(theorem F p4t_hcLd ((bound c set) (P B class) (g a b w set))
			#"(a = fe_hM /\ (pNat b /\ paLT b word_mod64)) /\ p4cS_ldRes P g b w B -> E. c (c = B /\ (fer_op word_V P g (ir_l3 b fe_hM w) c /\ p4cS_uVal P g c))"
			'anr)
		(theorem F p4t_hsLd ((bound f m x set) (P B class) (g a b c w set))
			#"((a = fe_hM /\ (pNat b /\ paLT b word_mod64)) /\ p4cS_ldRes P g b w B) /\ (c = B /\ (fer_op word_V P g (ir_l3 b fe_hM w) c /\ p4cS_uVal P g c)) -> f = g -> m = ir_l3 b a w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s c)"
			(let* ((H (sH 3 1))
					(FO `(Lsyl anl (Lsyl anr (Lsyl anr ,H))))
					(MEQ `(mEqTrd ,(sH 3 3) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl anl (Lsyl anl (Lsyl anl ,H))) (La1i mEqId)))))
					(FQ `(Lmpd ,MEQ (Lmpd ,(sH 3 2) (Lsyl (!! eal m) (Lsyl (!! eal f) ,FO))))))
				(with-dummies ()
					(sExps 3 `(Lmpd ,FQ (exp (iand (Lsyl anl anr) (bitrd (Lsyl (!! eal x) (Lsyl anr anr)) (La1i mSetEq)))))))))
		# Node step of a load: missing octets are undefined behaviour, present ones are below the heap length and pass the check
		(theorem F p4t_stepLd
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f a k x y i c o vm va z n t x9 hb Dv Qd Td b3 v9 b4 m4 c8 g2 s2 s3 set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f a k -> p4c_load f -> a = ir_l2 x y -> p4c_direct L D j M T x i -> p4c_arg L j M T y (ir_tWord ir_w64) -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T (Tb0 (Tb1 u4))) -> p4t_goal L D c0 Y p r tr o"
			(let* ((h (lambda (d i) (sUp d (sH 16 i))))
					(lv (lambda (d j) (sUp (- d j) 'anr)))
					(src (lambda (d) `(Lsyl anl ,(h d 1))))
					(wb (lambda (d) `(Lsyl p4t_dirWb ,(h d 11))))
					(LOOKX (lambda (d) `(Lsyl anl ,(lv d 1))))
					(RDX0 (lambda (d) `(Lsyl anr (Lsyl anr ,(lv d 1)))))
					(LOOKY (lambda (d) `(Lsyl anl ,(lv d 2))))
					(RDY0 (lambda (d) `(Lsyl anr (Lsyl anr ,(lv d 2)))))
					(zEz (lambda (d) `(Lsyl anl (Lsyl anl ,(lv d 3)))))
					(zEn (lambda (d) `(Lsyl anr (Lsyl anl ,(lv d 3)))))
					(TN (lambda (d) `(Lsyl anl (Lsyl anr ,(lv d 3)))))
					(STATE (lambda (d) `(Lsyl anr (Lsyl anr ,(lv d 3)))))
					(MEMS (lambda (d) `(Lsyl anr (Lsyl anr (Lsyl anr ,(h d 7))))))
					(AE (lambda (d) (sApp 'p4cS_dirVal (src d) (h d 7) (h d 11) (LOOKX d))))
					(HEAP (lambda (d) `(Lsyl anr (Lsyl anl (Lmpd ,(wb d) (Lsyl (!! eal i) ,(MEMS d)))))))
					(ND (lambda (d) `(mEqTrd ,(h d 8) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,(h d 10) (La1i mEqId)))))))
					(TEQ (lambda (d) `(mEqTrd ,(TN d) ,(ND d))))
					(FW (lambda (d) (sApp 'p4cS_fwordArg (h d 7) (h d 12) (LOOKY d))))
					(VW (lambda (d) `(Lsyl (iand (Lsyl indNatCv anl) anr) ,(FW d))))
					(NEG `(Lsyl p4t_goalU ,(sApp 'p4t_ldU (h 4 9) `(iand (Lsyl dne anr) (iand ,(LOOKX 4) ,(LOOKY 4))) (zEz 4) (TEQ 4) (STATE 4) (h 4 13))))
					(BOUND (sApp 'p4t_ldFits (h 4 9) 'anr (HEAP 4) (AE 4) (sApp 'p4t_hlen (h 4 1) (h 4 11)) (FW 4)))
					(BD (lambda (d) (lv d 5)))
					(hp (lambda (d) `(Lsyl p4cL_srcHeaps ,(src d))))
					(HIX (lambda (d) (sApp 'p4cH_hix (hp d) (wb d) `(mEqTrd (sylc p4cH_handle ,(hp d) ,(wb d)) (opsSym ,(AE d))))))
					(ENCHA (lambda (d) `(mEqTrd (La1i (p4cS_encMem ir_catS2)) (Lsyl p4cL_haCong ,(HIX d)))))
					(RDX (lambda (d) `(mpbid (bkM_rdD sem_ceqidd sem_ceqidd (mEqTrd ,(ENCHA d) (opsSym ,(lv d 6)))) ,(RDX0 d))))
					(RDY (lambda (d) `(mpbid (bkM_rdD sem_ceqidd sem_ceqidd (La1i (p4cS_encWord ir_catS2))) ,(RDY0 d))))
					(ENL (lambda (d) (sApp 'p4cS_fenDir (src d) (h d 2) (h d 3) (h d 4) (h d 11))))
					(XAX (lambda (d) (sApp 'p4cK_xaLt (h d 1) `(Lsyl p4cS_dirArg ,(h d 11)) (ENL d))))
					(XAY (lambda (d) (sApp 'p4cK_xaLt (h d 1) (h d 12) (ENL d))))
					(nHB (lambda (d) `(mpbird (Lsyl bNatCong ,(lv d 6)) (La1i p4cH_haNat))))
					(LIM (lambda (d) (sApp 'p4t_lim (h d 1) (h d 11))))
					(BZ (lambda (d)
						`(iand (Lsyl anl ,(BD d))
							,(sApp 'p4cH_limLt `(Lsyl anl (sylc p4cH_lenWord ,(h d 1) ,(wb d))) `(Lsyl indNatCv (Lsyl anl ,(BD d))) `(Lsyl anr ,(BD d))))))
					(NODEB (lambda (d) `(orld (iand ,(h d 8) (iand ,(h d 9) ,(h d 10))))))
					(SEGG (sApp 'p4t_segG (h 8 1) (h 8 2) (h 8 3) (h 8 4) (NODEB 8) (h 8 11) (h 8 6) (h 8 5) (RDY 8) (RDX 8) (XAY 8) (XAX 8) (VW 8)
						(nHB 8) `(Lsyl anr ,(BD 8)) `(Lsyl anl ,(lv 8 7)) `(Lsyl anr ,(lv 8 7)) (lv 8 8)))
					(FOKL (lambda (d) (sApp 'p4cS_fokN (src d) (h d 2) (h d 3) (h d 4) (h d 8) `(Lsyl orr (Lsyl orr ,(h d 9))))))
					(ENC (lambda (d) (sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) `(Lsyl anl ,(FOKL d)))))
					(VAL (sApp 'p4t_ldVal (h 9 1) (MEMS 9) (wb 9) (h 9 9) (BD 9)))
					(SEG2 (sApp 'p4t_segLd (h 10 1) (h 10 2) (h 10 3) (h 10 4) (h 10 8) (h 10 9) (h 10 10) (h 10 11) (h 10 6)
						`(Lsyl anl ,(lv 10 10)) `(Lsyl anl (Lsyl anr ,(lv 10 10))) (BZ 10)
						`(mEqTrd (Lsyl anl (Lsyl anl (Lsyl anl ,(lv 10 9)))) ,(lv 10 6)) `(Lsyl anr (Lsyl anl (Lsyl anl ,(lv 10 9))))
						`(Lsyl anr (Lsyl anl ,(lv 10 9))) `(Lsyl anr ,(lv 10 9)) (ENC 10)))
					(ROP (sApp '(p4t_rOp2 ir_setIsSet p4t_hcLd p4t_hsLd) (zEz 11) (zEn 11) (LOOKX 11) (LOOKY 11) `(iand ,(AE 11) ,(VW 11))
						`(sylc p4cS_loadedRes (Lsyl anr (Lsyl anr ,(lv 11 10))) ,(FW 11)) (TEQ 11) (STATE 11)))
					(R12 (lambda (d) (lv d 12)))
					(CEQ `(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl ,(R12 12))))))
					(WRC `(mpbird (Lsyl bkS_fwrCongX ,CEQ) (Lsyl anl (Lsyl anl ,(lv 12 11)))))
					(NEXT (sApp 'p4t_advLd (h 12 1) (h 12 2) (h 12 3) (h 12 4) (h 12 7) (h 12 8) (h 12 9) (h 12 10) (h 12 11) (LOOKX 12) (LOOKY 12)
						`(Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl ,(R12 12))))) WRC `(Lsyl anr (Lsyl anl (Lsyl anl ,(R12 12))))))
					(FIN (sApp 'p4t_finStep (h 13 1) (h 13 2) (h 13 3) (h 13 4) `(Lsyl orl (Lsyl bkS_isOpI ,(h 13 8))) (sApp 'p4c_sizeLoad (h 13 8) (h 13 9))
						`(Lsyl anr ,(lv 13 11)) '(La1i ir_setIsSet) `(Lsyl anr (Lsyl anl ,(lv 13 11))) (lv 13 13) (zEz 13) (zEn 13)
						`(Lsyl anl (Lsyl anr (Lsyl anl ,(R12 13)))) (sApp 'p4t_fnextOp (h 13 3) (h 13 4) (ND 13)) (h 13 14)
						`(Lsyl anl (Lsyl anr ,(R12 13))) `(Lsyl anr (Lsyl anr (Lsyl anl ,(R12 13)))) (h 13 13) (h 13 15) (h 13 16)))
					(POS
						`(Lmpd ,BOUND
							(exp
								(Lmpd (La1i (bkLc_natSet p4cH_haNat))
									,(sElim '(hb)
										`(Lmpd ,(sApp 'p4t_subEx (VW 6) `(Lsyl anl ,(LIM 6)))
											,(sElim '(Dv)
												`(Lmpd (Lsyl p4t_div63 (Lsyl anl (Lsyl anl anr)))
													,(sElim '(Qd Td)
														`(Lmpd ,SEGG
															,(sElim '(b3)
																`(Lmpd ,VAL
																	,(sElim '(v9)
																		`(Lmpd ,SEG2
																			,(sElim '(b4 m4)
																				`(Lmpd ,ROP ,(sElim '(c8 g2 s2) `(Lmpd ,NEXT ,(sElim '(s3) FIN))))))))))))))))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20
						aux21)
					(sExps 16
						`(Lmpd ,(sApp 'p4c_hereArg (h 0 7) `(Lsyl p4cS_dirArg ,(h 0 11)))
							,(sElim '(vm)
								`(Lmpd ,(sApp 'p4c_hereArg (h 1 7) (h 1 12))
									,(sElim '(va)
										`(Lmpd (Lsyl p4t_hereState ,(h 2 7))
											,(sElim '(z n t) `(casesda ,POS ,NEG)))))))))))))
