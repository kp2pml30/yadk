(define-library (backend amd64 step slots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 block encM) F) backend/amd64/block/encM:)
		(prefix (only (backend amd64 step heap) F) backend/amd64/step/heap:)
		(prefix (only (backend amd64 step bkLcong) F) backend/amd64/step/bkLcong:)
		(prefix (only (backend amd64 step dcell) F) backend/amd64/step/dcell:)
		(prefix (only (backend amd64 block image) F) backend/amd64/block/image:)
		(only (model yair irSem) sem-unfold)
		(only (model amd64 mem sem) bkM-lt bkM-nat)
		(only (backend amd64 block bkLcong) bkLc-c bkLc-cong bkLc-lemma)
		(prefix (only (backend amd64 step table) bkLc-tab) table:)
		(only (backend amd64 block dcell) sApp sCat sEexs sElim sUp)
		(only (backend amd64 block sNode) bkA bkE)
		(only (backend amd64 block image) iUp iH iExps iApp iHas iB iLdS iOr iElimN iShape iQE iU iMc))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/slots"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/block/encM:F)
		(import-unit F backend/amd64/step/heap:F)
		(import-unit F backend/amd64/step/bkLcong:F)
		(import-unit F backend/amd64/step/dcell:F)
		(import-unit F backend/amd64/block/image:F)
		(define bkLc-tab table:bkLc-tab)
		(theorem F p4cI_dkB ((L D class)) #"p4c_layout L D -> pNat (bk_dk (p4_old D)) /\ paLT (bk_dk (p4_old D)) word_mod8"
			(mm1-proof
				(let* ((DK '(Lsyl anl (Lsyl p4cL_srcData anl))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
						(list 'iand (list 'Lsyl 'anl DK)
							(list 'bkS_Tsyl3 'ordTrans (list 'Lsyl 'anl DK) (list 'Lsyl 'anr DK)
								(list 'La1i (bkM-lt 32 256))))))))
		# A phase with a 10-octet slot; phases below a numeral by cases
		(def F local p4cI_W ((L D J M T Q class) (dummy e set)) wff
			#"E. e (p4c_ins L D J M T Q e /\ bytes_seq e bk_ten)")
		(theorem F p4cI_wit ((L D J M T Q E class))
			#"p4c_ins L D J M T Q E -> bytes_seq E bk_ten -> p4cI_W L D J M T Q"
			'(exp @ Lmpd (Lsyl (!! p4cL_insSet e) anl) @ !! eximd e @ exp @ mpbird
				(aneqd (Lsyl p4cLc_k_ins_6 anr) (Lsyl wrW_seqCongM anr)) anl))
		(theorem F p4cI_gcZ ((X Y Q E Xc Yc class)) #"Xc = Yc -> (p4c_gcode X Y Xc Q E <-> p4c_gcode X Y Yc Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_gcode 2)))
		(theorem F p4cI_gcX ((Y Z Q E Xc Yc class)) #"Xc = Yc -> (p4c_gcode Xc Y Z Q E <-> p4c_gcode Yc Y Z Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_gcode 0)))
		(theorem F p4cI_gcY ((X Z Q E Xc Yc class)) #"Xc = Yc -> (p4c_gcode X Xc Z Q E <-> p4c_gcode X Yc Z Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_gcode 1)))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4c_gcode 'p4cI_gcX 'p4cI_gcY 'p4cI_gcZ mm1-undef mm1-undef))
		(theorem F p4cI_ucF ((X Z Q E Xc Yc class)) #"Xc = Yc -> (p4c_ucode Xc X Z Q E <-> p4c_ucode Yc X Z Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_ucode 0)))
		(theorem F p4cI_ucX ((F Z Q E Xc Yc class)) #"Xc = Yc -> (p4c_ucode F Xc Z Q E <-> p4c_ucode F Yc Z Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_ucode 1)))
		(theorem F p4cI_unF ((Xc Yc class)) #"Xc = Yc -> (p4c_unary Xc <-> p4c_unary Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_unary 0)))
		(theorem F p4cI_dirX ((L D J M T Xc Yc class) (r set)) #"Xc = Yc -> (p4c_direct L D J M T Xc r <-> p4c_direct L D J M T Yc r)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'p4c_direct 5))))
		(theorem F p4cI_dirR ((L D J M T X class) (r s set)) #"r =s s -> (p4c_direct L D J M T X r <-> p4c_direct L D J M T X s)"
			(with-dummies () '(aneqd xBelowIdx (!! exeqd h (!! exeqd k (aneq1d (Lsyl Teqeq2 (Lsyl p4cL_handleCong (bi2i mSetEq)))))))))
		# Node shapes give their `p4c_ins` disjunct
		(theorem F p4cI_insI0 ((L D J M T Q V class) (bound f a k set))
			#"bk_node L J M T = ir_op f a k -> p4c_immV L D f V -> Q = mz -> p4c_ins L D J M T Q (bk_eMovI x_rax V)"
			(let*
				((ops (lambda (w d) `(Lsyl ,w (Lsyl (!! iex f) (Lsyl (!! iex a) (Lsyl (!! iex k) (iand (Lsyl anll anl) ,d)))))))
					(old (lambda (d) `(Lsyl orl ,(ops '(Lsyl orl (Lsyl orl (Lsyl orl orl))) d)))) (new (lambda (d) `(Lsyl orr ,(ops 'orl d))))
					(val '(iand (Lsyl anr anl) (Lsyl bkLc_k_bk_eMovI_1 (Lsyl anr anr)))) (B `(iand (Lsyl anl anr) ,val)))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29)
					(bkE 3
						(list 'Lmpd (bkA 3 2)
							(list 'eord
								(list 'eord
									(list 'eord (sElim '(l) (old `(Lsyl orl (Lsyl orl (Lsyl orl (Lsyl orl (Lsyl (!! iex l) ,B)))))))
										(sElim '(v s) (old `(Lsyl orl (Lsyl orl (Lsyl orl (Lsyl orr (Lsyl (!! iex v) (Lsyl (!! iex s) ,B)))))))))
									(sElim '(h e) (old `(Lsyl orl (Lsyl orl (Lsyl orr (Lsyl (!! iex h) (Lsyl (!! iex e) ,B))))))))
								(sElim '(h) (new `(Lsyl orl (Lsyl orl (Lsyl (!! iex h) (iand (Lsyl anl anr) (orld ,val)))))))))))))
		(theorem F p4cI_insI1 ((L D J M T Q V class) (bound f a k set))
			#"bk_node L J M T = ir_op f a k -> p4c_immV L D f V -> Q = u1 -> p4c_ins L D J M T Q (bk_eSt x_rax (p4c_ca L (bk_en L J M T)))"
			(let*
				((ops (lambda (w d) `(Lsyl ,w (Lsyl (!! iex f) (Lsyl (!! iex a) (Lsyl (!! iex k) (iand (Lsyl anll anl) ,d)))))))
					(val '(iand (Lsyl anr anl) (La1i mEqId)))
					(old (lambda (d) `(Lsyl orl ,(ops '(Lsyl orl (Lsyl orl (Lsyl orl orl))) `(Lsyl orl (Lsyl orr (iand ,d ,val)))))))
					(new (lambda (d) `(Lsyl orr ,(ops 'orl d)))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29)
					(bkE 3
						(list 'Lmpd (bkA 3 2)
							(list 'eord
								(list 'eord
									(list 'eord (sElim '(l) (old '(Lsyl orl (Lsyl (!! iex l) (Lsyl anl anr)))))
										(sElim '(v s) (old '(Lsyl orr (Lsyl orl (Lsyl (!! iex v) (Lsyl (!! iex s) (Lsyl anl anr))))))))
									(sElim '(h e) (old '(Lsyl orr (Lsyl orr (Lsyl (!! iex h) (Lsyl (!! iex e) (Lsyl anl anr))))))))
								(sElim '(h) (new `(Lsyl orl (Lsyl orl (Lsyl (!! iex h) (iand (Lsyl anl anr) (orrd ,val)))))))))))))
		(theorem F p4cI_immC ((L D class) (f l set))
			#"(f = ir_fConst1 l \/ f = ir_fConst64 l) -> p4c_immV L D f l"
			(mm1-proof
				(let* ((LL '(opsSym (Lsyl (bi2i mSetEq) anl))))
					(let* ((E1 (list 'sylc 'ir_pairEq '(La1i mEqId) LL)))
						(with-dummies (aux1 aux2 aux3 aux4)
							(list 'orld (list 'orld
								(list 'orld (list '!! 'put 'l8 (list 'exp (list 'iand (list 'mpbid (list 'oreqd (list 'Lsyl 'Teqeq2 E1) (list 'Lsyl 'Teqeq2 E1)) 'anr) LL)))))))))))
		(theorem F p4cI_immA ((L D class) (f set) (bound v s set))
			#"f = ir_fAddr v s -> p4c_immV L D f (p4c_cv L v)"
			(mm1-proof
				(let* ((V8 '(Lsyl (bi2i mSetEq) anl)))
					(mm1-with-dummies (aux1 aux2 aux3)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_fAddr (cv v8) (cv s)) (list (list 'v8 V8))) (lambda (%v95) (tac-return (list 'opsSym %v95)))) (lambda (%v96) (tac-return (list 'mEqTrd 'anr %v96)))) (lambda (%v98) (tac-bind (tac-bind (bkLc-c bkLc-tab '(p4c_cv L (cv v8)) (list (list 'v8 V8))) (lambda (%v97) (tac-return (list 'opsSym %v97)))) (lambda (%v99) (tac-return (list 'iand %v98 %v99)))))) (lambda (%v100) (tac-return (list 'Lsyl '(!! iex s) %v100)))) (lambda (%v101) (tac-return (list 'exp %v101)))) (lambda (%v102) (tac-return (list '!! 'put 'v8 %v102))))
								(lambda (%v103) (tac-return (list 'orrd %v103))))
							(lambda (%v104) (tac-return (list 'orld (list 'orld %v104)))))))))
		(theorem F p4cI_immT ((L D class) (f set) (bound h e set))
			#"f = ir_fTable h e -> p4c_immV L D f (p4c_ta L D (bk_tix (p4_old D) h))"
			(mm1-proof
				(let* ((H8 '(Lsyl (bi2i mSetEq) anl)))
					(mm1-with-dummies (aux1 aux2 aux3)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_fTable (cv h8) (cv e)) (list (list 'h8 H8))) (lambda (%v106) (tac-return (list 'opsSym %v106)))) (lambda (%v107) (tac-return (list 'mEqTrd 'anr %v107)))) (lambda (%v109) (tac-bind (tac-bind (bkLc-c bkLc-tab '(p4c_ta L D (bk_tix (p4_old D) (cv h8))) (list (list 'h8 H8))) (lambda (%v108) (tac-return (list 'opsSym %v108)))) (lambda (%v110) (tac-return (list 'iand %v109 %v110)))))) (lambda (%v111) (tac-return (list 'Lsyl '(!! iex e) %v111)))) (lambda (%v112) (tac-return (list 'exp %v112))))
								(lambda (%v113) (tac-return (list '!! 'put 'h8 %v113))))
							(lambda (%v114) (tac-return (list 'orld (list 'orrd %v114)))))))))
		# Immediates are words: code addresses, table addresses
		(theorem F p4cI_cvW ((L D class) (v s set) (bound j b set))
			#"p4c_layout L D -> E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b) -> x_word (p4c_cv L v)"
			(mm1-proof
				(let* ((SRC '(Lsyl anl anl)) (WB '(Lsyl anl anr)))
					(let*
						((BLK
								(sApp 'p4cS_jBlkEq SRC WB (list 'Lsyl 'anl (list 'Lsyl 'bkS_fblockParts '(Lsyl anr anr)))))
							(AW (sApp 'p4cS_addrW 'anl '(La1i p4cL_bsNat) (sApp 'p4cS_bsLe SRC WB))))
						(refine
							(sElim '(j b)
								(list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'Lsyl 'bkL_addrCong (list 'Lsyl 'p4cLc_k_bs_1 BLK))) (list 'sylc 'bkS_31w (list 'Lsyl 'anl AW) (list 'Lsyl 'anr AW)))))))))
		(theorem F p4cI_caLt ((L D C class))
			#"p4c_layout L D -> pNat C -> paLT C (bk_ncells (p4_old D)) -> pNat (p4c_ca L C) /\ paLT (p4c_ca L C) u80000000"
			(let* ((nca '(sylc p4c_caNat (Lsyl anl anll) anlr)))
				(bkE 3
					(list 'iand nca
						(list 'bkS_Tsyl3 'ordTrans nca
							(list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Dadd02 nca))
								(list 'bkS_Tsyl3 'wrW_ltAddL '(La1i pZeroNat) nca (list 'La1i (bkM-lt 0 8))))
							'(bkS_Tsyl3 p4c_caLt anll anlr anr))))))
		(theorem F p4cI_taW ((L D class) (bound r set))
			#"p4c_layout L D -> word_below (bk_nt (p4_old D)) r -> x_word (p4c_ta L D r)"
			(mm1-proof
				(let*
					((nN '(La1i pTheNat)) (nr '(Lsyl indNatCv (Lsyl anl anr))) (nt '(La1i bkL_lenNat))
						(nfs '(La1i tu40)))
					(let* ((nrN (list 'sylc 'pMulNat nr nN)) (U (lambda (p) (list 'Lsyl p 'anl))))
						(let*
							((LT (sApp 'bkS_fcellLt (U nN) (U '(Lsyl anl anr)) (U '(Lsyl anr anr)) '(La1i pZeroNat) 'anr)))
							(let*
								((CL (sApp 'wrW_ltAddL (U nrN) (U nfs) (list 'mpbid (list 'Lsyl 'word_ltCongL (list 'Dadd02 (U nrN))) LT))))
								(let* ((CW (sApp 'p4cI_caLt '(Lsyl anl anl) (list 'sylc 'pAddNat (U nfs) (U nrN)) CL)) (E (list 'Lsyl 'Taddeq2 (list 'mEqTrd (list 'Tmuleq2d '(opsSym anr)) (list 'mEqTrd (list 'Dmul02 (U nr)) (list 'opsSym (list 'mEqTrd (list 'Tmuleq2d '(opsSym anr)) (list 'Dmul02 (U nt))))))))) (let* ((nC (list 'sylc 'pAddNat (U nfs) (list 'sylc 'pMulNat (U nt) (U nN))))) (with-dummies (aux1 aux2 aux3) (list 'exp (list 'Lmpd (list 'Lsyl 'bkS_TzeroLe nN) (list 'eord (list 'exp (list 'mpbird (list 'Lsyl 'bkS_xwCong (list 'Lsyl 'p4cLc_k_ca_1 E)) (list 'sylc 'bkS_31w (list 'sylc 'p4c_caNat '(Lsyl anl (Lsyl anl anl)) nC) '(Lsyl anr (Lsyl anl anl))))) (list 'exp (list 'sylc 'bkS_31w (list 'Lsyl 'anl CW) (list 'Lsyl 'anr CW)))))))))))))))
		(theorem F p4cI_tixW ((L D class) (h e set) (bound r set))
			#"p4c_layout L D -> E. r (word_below (bk_nt (p4_old D)) r /\ (bk_th (p4_old D) r = h /\ bk_te (p4_old D) r = e)) -> x_word (p4c_ta L D (bk_tix (p4_old D) h))"
			(sElim '(r)
				(list 'mpbird
					(list 'Lsyl 'bkS_xwCong
						(list 'Lsyl 'p4cLc_k_ta_2
							(sApp 'p4cS_ftix '(Lsyl anl anl) '(Lsyl anl anr) '(Lsyl anrl anr))))
					'(sylc p4cI_taW anl (Lsyl anl anr)))))
		# The `p4c_ins` bodies of operations with two arguments, `exit`, jumps, branches, jump argument copies
		(def F local p4cI_xyI ((L D J M T Q E X Y class) (f set) (dummy e set)) wff
			#"(f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) /\ ((Q = mz /\ E = bk_eLd x_rax (p4c_xa L (bk_en L J M T) X)) \/ (Q = u1 /\ E = bk_eLd x_rcx (p4c_xa L (bk_en L J M T) Y))) \/ f = ir_fAdd64 /\ (Q = u2 /\ E = bk_eAdd x_rcx x_rax) \/ f = ir_fSub64 /\ (Q = u2 /\ E = bk_eSub x_rcx x_rax) \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ (Q = Tb1 u1 /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T))) \/ f = ir_fEq64 /\ ((Q = u2 /\ E = bk_eSub x_rax x_rcx) \/ (Q = Tb1 u1 /\ E = bk_eMovI x_rax u1) \/ (Q = u4 /\ E = bk_eJrcxz (Tb0 (Tb1 u4))) \/ (Q = Tb1 u2 /\ E = bk_eMovI x_rax mz) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T)))) \/ (E. e (f = ir_fGet e /\ (p4c_mcode L D (bk_en L J M T) X Y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLdx) \/ (Q = u8 /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T))))) \/ (f = ir_fLtU64 /\ bk_ltCode (p4c_xa L (bk_en L J M T) X) (p4c_xa L (bk_en L J M T) Y) (p4c_ca L (bk_en L J M T)) Q E))")
		(def F local p4cI_xI ((L J M T Q E X class)) wff
			#"(Q = mz /\ E = bk_eLd x_rdi (p4c_xa L (bk_en L J M T) X)) \/ (Q = u1 /\ E = bk_eMovI x_rax x_exitNr) \/ (Q = u2 /\ E = bk_eSys)")
		(def F local p4cI_jI ((L J M T Q E X A class)) wff
			#"(Q = mz /\ E = bk_eLd x_rcx (p4c_xa L (bk_en L J M T) X)) \/ p4c_jcode L (bk_en L J M T) A Q E \/ (Q = pAdd (pMul u4 (bk_len A)) u1 /\ E = bk_eJmp)")
		(def F local p4cI_bI ((L J M T Q E X class)) wff
			#"(Q = mz /\ E = bk_eLd x_rcx (p4c_xa L (bk_en L J M T) X)) \/ (Q = u1 /\ E = bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) \/ (Q = u2 /\ E = bk_eMovI x_rcx (bk_addr (p4c_idx L J M u1 mz))) \/ (Q = Tb1 u1 /\ E = bk_eJmp) \/ (Q = u4 /\ E = bk_eMovI x_rcx (bk_addr (p4c_idx L J (ms M) mz mz))) \/ (Q = Tb1 u2 /\ E = bk_eJmp)")
		(def F local p4cI_jc ((L N A Q E T class)) wff
			#"(Q = pAdd (pMul u2 T) u1 /\ E = bk_eLd x_rax (p4c_xa L N (bk_at A T))) \/ (Q = pAdd (pMul u2 T) u2 /\ E = bk_eSt x_rax (p4c_ca L (pAdd N T))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) T)) u1 /\ E = bk_eLd x_rax (p4c_ca L (pAdd N T))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) T)) u2 /\ E = bk_eSt x_rax (p4c_ca L T))")
		(theorem F p4cI_xyX ((L D J M T Q E Y class) (f set) (Xc Yc class))
			#"Xc = Yc -> (p4cI_xyI L D J M T Q E Xc Y f <-> p4cI_xyI L D J M T Q E Yc Y f)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4cI_xyI 7))))
		(theorem F p4cI_xyY ((L D J M T Q E X class) (f set) (Xc Yc class))
			#"Xc = Yc -> (p4cI_xyI L D J M T Q E X Xc f <-> p4cI_xyI L D J M T Q E X Yc f)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4cI_xyI 8))))
		(theorem F p4cI_xIX ((L J M T Q E Xc Yc class))
			#"Xc = Yc -> (p4cI_xI L J M T Q E Xc <-> p4cI_xI L J M T Q E Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_xI 6)))
		(theorem F p4cI_jIX ((L J M T Q E A Xc Yc class))
			#"Xc = Yc -> (p4cI_jI L J M T Q E Xc A <-> p4cI_jI L J M T Q E Yc A)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_jI 6)))
		(theorem F p4cI_jIA ((L J M T Q E X Xc Yc class))
			#"Xc = Yc -> (p4cI_jI L J M T Q E X Xc <-> p4cI_jI L J M T Q E X Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'p4cI_jI 7))))
		(theorem F p4cI_bIX ((L J M T Q E Xc Yc class))
			#"Xc = Yc -> (p4cI_bI L J M T Q E Xc <-> p4cI_bI L J M T Q E Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_bI 6)))
		(theorem F p4cI_jcT ((L N A Q E Xc Yc class))
			#"Xc = Yc -> (p4cI_jc L N A Q E Xc <-> p4cI_jc L N A Q E Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_jc 5)))
		(theorem F p4cI_mcX ((L D N Y Q E Xc Yc class))
			#"Xc = Yc -> (p4c_mcode L D N Xc Y Q E <-> p4c_mcode L D N Yc Y Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_mcode 3)))
		(theorem F p4cI_mcY ((L D N X Q E Xc Yc class))
			#"Xc = Yc -> (p4c_mcode L D N X Xc Q E <-> p4c_mcode L D N X Yc Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4c_mcode 4)))
		(theorem F p4cI_insXY ((L D J M T Q class) (bound f a k x y set) (E (class x y)))
			#"bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> p4cI_xyI L D J M T Q E x y f -> p4c_ins0 L D J M T Q E"
			(mm1-proof
				(let*
					((G (lambda (p) (list 'Lsyl p '(Lsyl anr anr)))) (X8 '(Lsyl (bi2i mSetEq) (Lsyl anl anr)))
						(Y8 '(Lsyl (bi2i mSetEq) anl)))
					(let*
						((BODY
								(list 'iand (list 'mEqTrd (G (bkA 3 2)) (list 'opsSym (list 'sylc 'ir_pairEq X8 (list 'sylc 'ir_pairEq Y8 '(La1i mEqId))))) (list 'mpbird (list 'bitrd (list 'Lsyl 'p4cI_xyX X8) (list 'Lsyl 'p4cI_xyY Y8)) (G (bkA 3 3))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
							(bkE 3
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand (bkA 3 1) (list 'orrd (list '!! 'put 'x8 (list 'exp (list '!! 'put 'y8 (list 'exp BODY)))))))))))))))))))
		(theorem F p4cI_insS ((L D J M T Q class) (bound f a k e x y z set) (E (class x y z)))
			#"bk_node L J M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> (p4c_mcode L D (bk_en L J M T) x y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLd x_rax (p4c_xa L (bk_en L J M T) z))) \/ (Q = u8 /\ E = bk_eStx) -> p4c_ins0 L D J M T Q E"
			(mm1-proof
				(let*
					((G (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anr anr)))))
						(X8 '(Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))))
						(Y8 '(Lsyl (bi2i mSetEq) (Lsyl anl anr))) (Z8 '(Lsyl (bi2i mSetEq) anl)))
					(let*
						((BODY
								(list 'iand (list 'mEqTrd (G (bkA 4 3)) (list 'opsSym (list 'sylc 'ir_pairEq X8 (list 'sylc 'ir_pairEq Y8 (list 'sylc 'ir_pairEq Z8 '(La1i mEqId)))))) (list 'mpbird (list 'oreqd (list 'oreqd (list 'bitrd (list 'Lsyl 'p4cI_mcX X8) (list 'Lsyl 'p4cI_mcY Y8)) (list 'aneq2d (list 'Lsyl 'Teqeq2 (list 'Lsyl 'bkLc_k_bk_eLd_1 (list 'Lsyl 'p4cLc_k_xa_2 Z8))))) 'biidd) (G (bkA 4 4))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							(bkE 4
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand (bkA 4 1) (list 'Lsyl '(!! iex e) (list 'iand (bkA 4 2) (list '!! 'put 'x8 (list 'exp (list '!! 'put 'y8 (list 'exp (list '!! 'put 'z8 (list 'exp BODY))))))))))))))))))))))
		(theorem F p4cI_insX ((L D J M T Q class) (bound x set) (E (class x)))
			#"bk_node L J M T = ir_exit x -> p4cI_xI L J M T Q E x -> p4c_ins0 L D J M T Q E"
			(mm1-proof
				(let* ((X8 '(Lsyl (bi2i mSetEq) anl)))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_exit (cv x8)) (list (list 'x8 X8))) (lambda (%v116) (tac-return (list 'opsSym %v116)))) (lambda (%v117) (tac-return (list 'mEqTrd '(Lsyl anl anr) %v117)))) (lambda (%v118) (tac-return (list 'iand %v118 (list 'mpbird (list 'Lsyl 'p4cI_xIX X8) '(Lsyl anr anr)))))) (lambda (%v119) (tac-return (list 'exp %v119)))) (lambda (%v120) (tac-return (list '!! 'put 'x8 %v120)))) (lambda (%v121) (tac-return (list 'Lsyl 'orr %v121)))) (lambda (%v122) (tac-return (list 'Lsyl 'orl %v122))))
								(lambda (%v123) (tac-return (list 'Lsyl 'orl %v123))))
							(lambda (%v124) (tac-return (bkE 2 %v124))))))))
		(theorem F p4cI_insJ ((L D J M T Q class) (bound x a set) (E (class x a)))
			#"bk_node L J M T = ir_jmp x a -> p4cI_jI L J M T Q E x a -> p4c_ins0 L D J M T Q E"
			(mm1-proof
				(let*
					((X8 '(Lsyl (bi2i mSetEq) (Lsyl anl anr))) (A8 '(Lsyl (bi2i mSetEq) anl))
						(G (lambda (p) (list 'Lsyl p '(Lsyl anr anr)))))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_jmp (cv x8) (cv a8)) (list (list 'x8 X8) (list 'a8 A8))) (lambda (%v126) (tac-return (list 'opsSym %v126)))) (lambda (%v127) (tac-return (list 'mEqTrd (G 'anl) %v127)))) (lambda (%v128) (tac-return (list 'iand %v128 (list 'mpbird (list 'bitrd (list 'Lsyl 'p4cI_jIX X8) (list 'Lsyl 'p4cI_jIA A8)) (G 'anr)))))) (lambda (%v129) (tac-return (list 'exp %v129)))) (lambda (%v130) (tac-return (list '!! 'put 'a8 %v130)))) (lambda (%v131) (tac-return (list 'exp %v131)))) (lambda (%v132) (tac-return (list '!! 'put 'x8 %v132)))) (lambda (%v133) (tac-return (list 'Lsyl 'orr %v133))))
								(lambda (%v134) (tac-return (list 'Lsyl 'orl %v134))))
							(lambda (%v135) (tac-return (bkE 2 %v135))))))))
		(theorem F p4cI_insBr ((L D J M T Q class) (bound x b c set) (E (class x)))
			#"bk_node L J M T = ir_br x b c -> p4cI_bI L J M T Q E x -> p4c_ins0 L D J M T Q E"
			(mm1-proof
				(let* ((X8 '(Lsyl (bi2i mSetEq) anl)))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_br (cv x8) (cv b) (cv c)) (list (list 'x8 X8))) (lambda (%v137) (tac-return (list 'opsSym %v137)))) (lambda (%v138) (tac-return (list 'mEqTrd '(Lsyl anl anr) %v138)))) (lambda (%v139) (tac-return (list 'iand %v139 (list 'mpbird (list 'Lsyl 'p4cI_bIX X8) '(Lsyl anr anr)))))) (lambda (%v140) (tac-return (list 'Lsyl '(!! iex c) %v140)))) (lambda (%v141) (tac-return (list 'Lsyl '(!! iex b) %v141)))) (lambda (%v142) (tac-return (list 'exp %v142)))) (lambda (%v143) (tac-return (list '!! 'put 'x8 %v143))))
								(lambda (%v144) (tac-return (list 'Lsyl 'orr %v144))))
							(lambda (%v145) (tac-return (bkE 2 %v145))))))))
		(theorem F p4cI_jcI ((L N A Q E T class))
			#"pNat T -> paLT T (bk_len A) -> p4cI_jc L N A Q E T -> p4c_jcode L N A Q E"
			(bkE 3
				(list '!! 'opsUseNat 't9 '(Lsyl anl anl)
					(list 'Lsyl '(!! iex t9)
						(list 'iand
							(list 'iand 'anrl (list 'mpbird '(Lsyl word_ltCongL anrr) '(Lsyl anlr anl)))
							'(mpbird (Lsyl p4cI_jcT anrr) (Lsyl anr anl)))))))
		(define (iPh INS SEQ) (list 'exp (list 'sylc 'p4cI_wit (list 'Lsyl 'orl INS) SEQ)))
		(define (iPh1 INS SEQ) (list 'exp (list 'sylc 'p4cI_wit INS SEQ)))
		(define (iCaN ok c) (list 'sylc 'p4c_caNat (list 'Lsyl 'anl ok) c))
		(define (iMcSeq i ok XA)
			(mm1-nth i
				(list (list 'Lsyl 'bkI_sLdC XA) (list 'Lsyl 'bkI_sShr (list 'Lsyl 'p4cI_dkB ok))
					'(La1i bkI_sJz28) '(La1i (ax_mp bkS_x0W bkI_sMvC)) '(La1i bkI_sJmp)
					(list 'Lsyl 'bkI_sLdC XA) (list 'Lsyl 'bkI_sLdD XA))))
		(theorem F p4cI_wImm ((L D J M T V class) (bound f a k set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_op f a k -> p4c_immV L D f V /\ a = cz -> x_word V -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(let* ((h (lambda (k) (iU (iH 5 k)))))
				(iExps 5
					(iShape 2 (iH 5 5) (list 'sylc 'p4c_sizeImm (iH 5 2) (iH 5 3))
						(list (iPh1 (iApp 'p4cI_insI0 (h 2) (list 'Lsyl 'anl (h 3)) 'anr) (list 'Lsyl 'bkI_sMvA (h 4)))
							(iPh1 (iApp 'p4cI_insI1 (h 2) (list 'Lsyl 'anl (h 3)) 'anr)
								(list 'Lsyl 'bkI_sStA (iCaN (h 1) '(La1i bkI_enNat)))))))))
		(define (iBinPf kind)
			(mm1-lazy
				(let* ((h (lambda (k) (iU (iH 5 k)))))
					(let* ((F% (h 4)) (XA (iCaN (h 1) '(La1i pTheNat))) (EN (iCaN (h 1) '(La1i bkI_enNat))))
						(let*
							((FK (mm1-nth kind (list (list 'orld (list 'orld F%)) (list 'orld (list 'orrd F%)) (list 'orrd F%))))
								(P (lambda (xy sq) (iPh (iApp 'p4cI_insXY (h 2) (h 3) xy) sq))))
							(let*
								((P01 (list (P (iOr 6 1 (list 'iand FK (list 'orld iQE))) (list 'Lsyl 'bkI_sLdA XA)) (P (iOr 6 1 (list 'iand FK (list 'orrd iQE))) (list 'Lsyl 'bkI_sLdC XA)))) (ST (list 'Lsyl 'bkI_sStA EN)))
								(let* ((SZ (mm1-nth kind (list (list 'sylc 'p4c_sizeAS (iH 5 2) (list 'orld (iH 5 4))) (list 'sylc 'p4c_sizeAS (iH 5 2) (list 'orrd (iH 5 4))) (list 'Lsyl 'p4c_sizeEq (list 'mEqTrd (iH 5 2) (list 'bkS_n3Eq (iH 5 4) '(La1i mEqId) '(La1i mEqId))))))) (HS (mm1-nth kind (list (list (P (iOr 6 2 (list 'iand F% iQE)) '(La1i bkI_sAdd)) (P (iOr 6 4 (list 'iand (list 'orld F%) iQE)) ST)) (list (P (iOr 6 3 (list 'iand F% iQE)) '(La1i bkI_sSubCA)) (P (iOr 6 4 (list 'iand (list 'orrd F%) iQE)) ST)) (list (P (iOr 6 5 (list 'iand F% (iOr 5 1 iQE))) '(La1i bkI_sSubAC)) (P (iOr 6 5 (list 'iand F% (iOr 5 2 iQE))) '(La1i (ax_mp bkI_w1 bkI_sMvA))) (P (iOr 6 5 (list 'iand F% (iOr 5 3 iQE))) '(La1i bkI_sJz18)) (P (iOr 6 5 (list 'iand F% (iOr 5 4 iQE))) '(La1i (ax_mp bkS_x0W bkI_sMvA))) (P (iOr 6 5 (list 'iand F% (iOr 5 5 iQE))) ST)))))) (tac-return (iExps 5 (iShape (if (= kind 2) 7 4) (iH 5 5) SZ (sCat P01 HS)))))))))))
		(theorem F p4cI_wAdd ((L D J M T class) (bound f a k x y set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fAdd64 -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (iBinPf 0))))
		(theorem F p4cI_wSub ((L D J M T class) (bound f a k x y set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fSub64 -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (iBinPf 1))))
		(theorem F p4cI_wEq ((L D J M T class) (bound f a k x y set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fEq64 -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) (iBinPf 2))))
		(theorem F p4cI_ltI ((L D J M T Q class) (bound f a k x y set) (E (class x y)))
			#"bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fLtU64 -> bk_ltCode (p4c_xa L (bk_en L J M T) x) (p4c_xa L (bk_en L J M T) y) (p4c_ca L (bk_en L J M T)) Q E -> p4c_ins0 L D J M T Q E"
			(with-dummies (aux1)
				(bkE 4
					(iApp 'p4cI_insXY (bkA 4 1) (bkA 4 2)
						(list 'orrd (list 'orrd (list 'iand (bkA 4 3) (bkA 4 4))))))))
		(theorem F p4cI_wLt ((L D J M T class) (bound f a k x y set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fLtU64 -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (k) (iU (iH 5 k)))))
					(let ((xa (iCaN (h 1) '(La1i pTheNat))))
						(let
							((sz (list 'Lsyl 'p4c_sizeLt (list 'mEqTrd (iH 5 2) (list 'bkS_n3Eq (iH 5 4) '(La1i mEqId) '(La1i mEqId))))))
							(let
								((seq (list (list 'Lsyl 'bkI_sLdC xa) (list 'Lsyl 'bkI_sLdA xa) '(La1i bkI_sSubAC) '(La1i bkI_s63) '(La1i bkI_moveCD) '(La1i bkI_moveAC) '(La1i bkI_s63) '(La1i bkI_moveCA) (list 'Lsyl 'bkI_sLdC xa) '(La1i bkI_s63) '(La1i bkI_sSubAC) '(La1i bkI_sJz18) '(La1i bkI_moveAD) (list 'Lsyl 'bkI_stD (iCaN (h 1) '(La1i bkI_enNat))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (iExps 5 (iShape 14 (iH 5 5) sz (map (lambda (j) (iPh (iApp 'p4cI_ltI (h 2) (h 3) (h 4) (iOr 14 (+ j 1) iQE)) (mm1-nth j seq))) '(0 1 2 3 4 5 6 7 8 9 10 11 12 13)))))))))))
		(theorem F p4cI_wGet ((L D J M T class) (bound f a k e x y set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l2 x y -> f = ir_fGet e -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (k) (iU (iH 5 k)))))
					(let*
						((XA (iCaN (h 1) '(La1i pTheNat)))
							(P
								(lambda (inner sq) (iPh (iApp 'p4cI_insXY (h 2) (h 3) (iOr 6 6 (list 'orld (list 'Lsyl '(!! iex e) (list 'iand (h 4) inner))))) sq))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
							(iExps 5
								(iShape 9 (iH 5 5) (list 'Lsyl 'p4c_sizeGet (list 'mEqTrd (iH 5 2) (list 'bkS_n3Eq (iH 5 4) '(La1i mEqId) '(La1i mEqId)))) (sCat (map (lambda (i) (P (iMc i) (iMcSeq i (h 1) XA))) '(0 1 2 3 4 5 6)) (list (P (iOr 3 2 iQE) '(La1i bkI_sLdx)) (P (iOr 3 3 iQE) (list 'Lsyl 'bkI_sStA (iCaN (h 1) '(La1i bkI_enNat)))))))))))))
		(theorem F p4cI_wSet ((L D J M T class) (bound f a k e x y z set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (k) (iU (iH 5 k)))))
					(let*
						((XA (iCaN (h 1) '(La1i pTheNat)))
							(P (lambda (d sq) (iPh (iApp 'p4cI_insS (h 2) (h 3) (h 4) d) sq))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
							(iExps 5
								(iShape 9 (iH 5 5) (list 'Lsyl 'p4c_sizeSet (list 'mEqTrd (iH 5 2) (list 'bkS_n3Eq (iH 5 3) '(La1i mEqId) '(La1i mEqId)))) (sCat (map (lambda (i) (P (iMc i) (iMcSeq i (h 1) XA))) '(0 1 2 3 4 5 6)) (list (P (iOr 3 2 iQE) (list 'Lsyl 'bkI_sLdA XA)) (P (iOr 3 3 iQE) '(La1i bkI_sStx)))))))))))
		(theorem F p4cI_wExit ((L D J M T class) (bound x set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_exit x -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (k) (iU (iH 3 k)))))
					(let* ((P (lambda (i sq) (iPh (iApp 'p4cI_insX (h 2) (iOr 3 i iQE)) sq))))
						(with-dummies (aux1 aux2)
							(iExps 3
								(iShape 3 (iH 3 3) (list 'Lsyl 'p4c_sizeExit (iH 3 2)) (list (P 1 (list 'Lsyl 'bkI_sLdI (iCaN (h 1) '(La1i pTheNat)))) (P 2 '(La1i (ax_mp bkI_w60 bkI_sMvA))) (P 3 '(La1i bkI_sSys))))))))))
		(theorem F p4cI_idxLe ((L D class) (j set) (M T class))
			#"p4c_src L D -> word_below (bk_nb L) j -> pNat M -> paLT M (ms (bk_n L j)) -> pNat T -> (paLT T (bk_gl L j M) \/ T = bk_gl L j M) -> word_le (p4c_idx L j M T mz) (p4c_total L)"
			(mm1-proof
				(let*
					((h (lambda (k) (iH 6 k))) (nS '(La1i bkS_sumNat))
						(RW
							(lambda (e p)
								(list 'mpbid (list 'oreqd (list 'Lsyl 'ordLtCongR e) (list 'Lsyl 'Teqeq2 e)) p))))
					(let*
						((nj (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 2)))) (nGS (list 'sylc 'pAddNat nS nS)))
						(let*
							((A1 (sApp 'bkS_sumLe (h 5) '(La1i pTheNat) '(La1i p4cL_szH) (h 6)))
								(A3 (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkS_sumSucc (h 3)) (list 'Taddeq2d (list 'Lsyl 'p4cL_gszAt (h 3))))))
								(A4 (sApp 'bkS_sumLe (list 'Lsyl 'pSuccNat (h 3)) '(La1i (pSuccNat pTheNat)) '(La1i p4cL_gszH) (sApp 'bkI_ltSle (h 3) '(La1i (pSuccNat pTheNat)) (h 4))))
								(A7 (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkS_sumSucc nj) (list 'Taddeq2d (list 'Lsyl 'p4cL_bszAt nj)))))
								(A8 (sApp 'bkS_sumLe (list 'Lsyl 'pSuccNat nj) '(La1i bkL_lenNat) '(La1i p4cL_bszH) (sApp 'bkI_ltSle nj '(La1i bkL_lenNat) (list 'Lsyl 'anr (h 2))))))
							(let* ((A5 (sApp 'bkI_leTr nGS (RW A3 (sApp 'bkI_leAdd nS nS A1)) A4)))
								(let* ((A9 (sApp 'bkI_leTr (list 'sylc 'pAddNat nS nGS) (RW A7 (sApp 'bkI_leAdd nGS nS A5)) A8)) (IE '(opsSym (Taddeq2d (Taddeq2d (Dadd02 (La1i bkS_sumNat))))))) (let* ((nX '(La1i (bkS_TaddNat bkS_sumNat))) (KE (list 'opsSym (list 'Daddass '(La1i p4cL_k0Nat) nS nX)))) (with-dummies (aux1 aux2 aux3 aux4 aux5) (iExps 6 (list 'sylc 'bkS_leW '(La1i (bkS_TaddNat p4cL_bsNat)) (list 'mpbid (list 'oreqd (list 'Lsyl 'word_ltCongL KE) (list 'Lsyl 'Teqeq1 KE)) (list 'sylc 'p4cL_k0Le nX (list 'mpbid (list 'oreqd (list 'Lsyl 'word_ltCongL IE) (list 'Lsyl 'Teqeq1 IE)) A9))))))))))))))
		(theorem F p4cI_brW ((L D T class))
			#"p4c_layout L D -> pNat T -> word_le T (p4c_total L) -> x_word (bk_addr T)"
			(let* ((AW (iApp 'p4cS_addrW (iH 3 1) (iH 3 2) (iH 3 3))))
				(iExps 3 (list 'sylc 'bkS_31w (list 'Lsyl 'anl AW) (list 'Lsyl 'anr AW)))))
		(theorem F p4cI_wBr ((L D class) (j M T set) (bound x b c set) (q set))
			#"p4c_layout L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> T = mz -> bk_node L j M T = ir_br x b c -> word_below (p4c_size L j M T) q -> p4cI_W L D j M T q"
			(mm1-proof
				(let*
					((SRC (list 'Lsyl 'anl (iH 6 1))) (nM (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (iH 6 3))))
						(NI '(La1i (bkS_TaddNat p4cL_bsNat))))
					(let*
						((BRS
								(iApp 'p4c_idxBr SRC (iH 6 2) (iH 6 3) (list 'Lsyl 'bkL_isBrI (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_node_3 (list 'opsSym (iH 6 4))) (iH 6 5))))))
						(let*
							((W2 (iApp 'p4cI_brW (iH 6 1) NI (iApp 'p4cI_idxLe SRC (iH 6 2) nM (list 'Lsyl 'anr (iH 6 3)) '(La1i tu1) (list 'orld (list 'Lsyl 'anl BRS)))))
								(W4 (iApp 'p4cI_brW (iH 6 1) NI (iApp 'p4cI_idxLe SRC (iH 6 2) (list 'Lsyl 'pSuccNat nM) (list 'Lsyl 'anl (list 'Lsyl 'anr BRS)) '(La1i pZeroNat) (list 'orld (list 'Lsyl 'anr (list 'Lsyl 'anr BRS)))))))
							(let* ((P (lambda (i sq) (iPh (iApp 'p4cI_insBr (iU (iH 6 5)) (iOr 6 i iQE)) sq))))
								(with-dummies (aux1 aux2) (iExps 6 (iShape 6 (iH 6 6) (list 'Lsyl 'p4c_sizeBr (iH 6 5)) (list (P 1 (list 'Lsyl 'bkI_sLdC (iCaN (iU (iH 6 1)) '(La1i pTheNat)))) (P 2 '(La1i bkI_sJz28)) (P 3 (list 'Lsyl 'bkI_sMvC (iU W2))) (P 4 '(La1i bkI_sJmp)) (P 5 (list 'Lsyl 'bkI_sMvC (iU W4))) (P 6 '(La1i bkI_sJmp))))))))))))
		(theorem F p4cI_wJmp ((L D J M T class) (bound x a set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_jmp x a -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(mm1-proof
				(let* ((h (lambda (n k) (sUp n (iH 3 k)))))
					(let*
						((XA (lambda (n) (iCaN (h n 1) '(La1i pTheNat))))
							(nT '(Lsyl indNatCv (Lsyl anll anr))) (ltT '(Lsyl anlr anr)))
						(let*
							((PJ (lambda (i sq) (iPh (iApp 'p4cI_insJ (h 2 2) (iOr 3 2 (iApp 'p4cI_jcI (sUp 1 nT) (sUp 1 ltT) (iOr 4 i iQE)))) sq)))
								(EN (list 'sylc 'pAddNat '(La1i bkI_enNat) (sUp 1 nT))))
							(let*
								((HJ (sElim '(t9) (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'eord (list 'eord (PJ 1 (list 'Lsyl 'bkI_sLdA (XA 2))) (PJ 2 (list 'Lsyl 'bkI_sStA (iCaN (h 2 1) EN)))) (PJ 3 (list 'Lsyl 'bkI_sLdA (iCaN (h 2 1) EN)))) (PJ 4 (list 'Lsyl 'bkI_sStA (iCaN (h 2 1) (sUp 1 nT)))))))) (WQ (iH 3 3)))
								(with-dummies (aux1 aux2 aux3 aux4) (iExps 3 (list 'Lmpd (iApp 'bkI_jCases '(La1i bkL_lenNat) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl WQ)) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Lsyl 'p4c_sizeJmp (iH 3 2))) (list 'Lsyl 'anr WQ))) (list 'eord (list 'eord (iPh (iApp 'p4cI_insJ (h 1 2) (iOr 3 1 iQE)) (list 'Lsyl 'bkI_sLdC (XA 1))) (iPh (iApp 'p4cI_insJ (h 1 2) (iOr 3 3 iQE)) '(La1i bkI_sJmp))) HJ))))))))))
		# Every phase of every node has a 10-octet slot, by the node's kind and shape
		# The byte operations. `sv n i`: variable `i` of `n` renamed ones equals the one it stands for
		(define (sv n i) (let loop ((k (- n i)) (p 'anl)) (if (= k 0) `(Lsyl (bi2i mSetEq) (Lsyl eqcom ,p)) (loop (- k 1) (if (eq? p 'anl) '(Lsyl anl anr) `(Lsyl ,p anr))))))
		(define (svr n i) (let loop ((k (- n i)) (p 'anl)) (if (= k 0) `(Lsyl (bi2i mSetEq) ,p) (loop (- k 1) (if (eq? p 'anl) '(Lsyl anl anr) `(Lsyl ,p anr))))))
		(define (svs n i) (let loop ((k (- n i)) (p 'anl)) (if (= k 0) p (loop (- k 1) (if (eq? p 'anl) '(Lsyl anl anr) `(Lsyl ,p anr))))))
		(define (outer n p) (if (= n 0) p `(Lsyl ,(outer (- n 1) p) anr)))
		(define (puts xs p) (if (null? xs) p `(!! put ,(car xs) (exp ,(puts (cdr xs) p)))))
		(define (node-at n h) `(mEqTrd ,(outer n h) (bkS_n3Eq ,(sv n 1) ,(sv n 2) ,(sv n 3))))
		(def F local p4cI_lc ((L D J M T Q E F X Y class) (r set)) wff
			#"p4c_gcode (p4c_xa L (bk_en L J M T) X) (p4c_xa L (bk_en L J M T) Y) (p4c_lim F (p4_hlen D r)) Q E \/ (Q = u10 /\ E = p4c_ldOp F) \/ (Q = Tb1 u8 /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T)))")
		(def F local p4cI_sc ((L D J M T Q E F X Y Z class) (r set)) wff
			#"p4c_gcode (p4c_xa L (bk_en L J M T) X) (p4c_xa L (bk_en L J M T) Y) (p4c_lim F (p4_hlen D r)) Q E \/ (Q = u10 /\ E = bk_eLd x_rax (p4c_xa L (bk_en L J M T) Z)) \/ (Q = Tb1 u8 /\ E = p4c_stOp F)")
		(theorem F p4cI_lcF ((L D J M T Q E X Y Xc Yc class) (r set)) #"Xc = Yc -> (p4cI_lc L D J M T Q E Xc X Y r <-> p4cI_lc L D J M T Q E Yc X Y r)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_lc 7)))
		(theorem F p4cI_lcX ((L D J M T Q E F Y Xc Yc class) (r set)) #"Xc = Yc -> (p4cI_lc L D J M T Q E F Xc Y r <-> p4cI_lc L D J M T Q E F Yc Y r)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_lc 8)))
		(theorem F p4cI_lcY ((L D J M T Q E F X Xc Yc class) (r set)) #"Xc = Yc -> (p4cI_lc L D J M T Q E F X Xc r <-> p4cI_lc L D J M T Q E F X Yc r)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_lc 9)))
		(theorem F p4cI_lcR ((L D J M T Q E F X Y class) (r s set)) #"r =s s -> (p4cI_lc L D J M T Q E F X Y r <-> p4cI_lc L D J M T Q E F X Y s)"
			'(oreq1d (oreq1d (Lsyl p4cI_gcZ (Lsyl p4cL_limZ (Lsyl p4cL_hlenCong (bi2i mSetEq)))))))
		(theorem F p4cI_scF ((L D J M T Q E X Y Z Xc Yc class) (r set)) #"Xc = Yc -> (p4cI_sc L D J M T Q E Xc X Y Z r <-> p4cI_sc L D J M T Q E Yc X Y Z r)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_sc 7)))
		(theorem F p4cI_scX ((L D J M T Q E F Y Z Xc Yc class) (r set)) #"Xc = Yc -> (p4cI_sc L D J M T Q E F Xc Y Z r <-> p4cI_sc L D J M T Q E F Yc Y Z r)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_sc 8)))
		(theorem F p4cI_scY ((L D J M T Q E F X Z Xc Yc class) (r set)) #"Xc = Yc -> (p4cI_sc L D J M T Q E F X Xc Z r <-> p4cI_sc L D J M T Q E F X Yc Z r)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_sc 9)))
		(theorem F p4cI_scZ ((L D J M T Q E F X Y Xc Yc class) (r set)) #"Xc = Yc -> (p4cI_sc L D J M T Q E F X Y Xc r <-> p4cI_sc L D J M T Q E F X Y Yc r)"
			(mm1-proof (bkLc-cong bkLc-tab 'p4cI_sc 10)))
		(theorem F p4cI_scR ((L D J M T Q E F X Y Z class) (r s set)) #"r =s s -> (p4cI_sc L D J M T Q E F X Y Z r <-> p4cI_sc L D J M T Q E F X Y Z s)"
			'(oreq1d (oreq1d (Lsyl p4cI_gcZ (Lsyl p4cL_limZ (Lsyl p4cL_hlenCong (bi2i mSetEq)))))))
		(theorem F p4cI_insLoad ((L D J M T Q E class) (f a k x y r set))
			#"bk_node L J M T = ir_op f a k -> p4c_load f -> a = ir_l2 x y -> p4c_direct L D J M T x r -> p4cI_lc L D J M T Q E f x y r -> p4c_ins1 L D J M T Q E"
			(with-dummies (aux1 aux2)
				(bkE 5
					`(Lsyl orl
						,(puts '(f2 a2 k2)
							`(iand ,(node-at 3 (bkA 5 1))
								(orrd (iand (mpbird (Lsyl p4cL_loadCong ,(svr 3 1)) ,(outer 3 (bkA 5 2)))
										,(puts '(x2 y2 r2)
											`(iand (mEqTrd ,(svr 6 2) (mEqTrd ,(outer 6 (bkA 5 3)) (sylc ir_pairEq ,(sv 6 4) (sylc ir_pairEq ,(sv 6 5) (La1i mEqId)))))
												(iand (mpbird (bitrd (Lsyl p4cI_dirX ,(svr 6 4)) (Lsyl p4cI_dirR ,(svs 6 6))) ,(outer 6 (bkA 5 4)))
													(mpbird (bitrd (Lsyl p4cI_lcF ,(svr 6 1)) (bitrd (Lsyl p4cI_lcX ,(svr 6 4)) (bitrd (Lsyl p4cI_lcY ,(svr 6 5)) (Lsyl p4cI_lcR ,(svs 6 6))))) ,(outer 6 (bkA 5 5))))))))))))))
		(theorem F p4cI_insStore ((L D J M T Q E class) (f a k x y z r set))
			#"bk_node L J M T = ir_eff f a k -> p4c_store f -> a = ir_l3 x y z -> p4c_direct L D J M T x r -> p4cI_sc L D J M T Q E f x y z r -> p4c_ins1 L D J M T Q E"
			(with-dummies (aux1)
				(bkE 5
					`(Lsyl orr
						,(puts '(f2 a2 k2)
							`(iand ,(node-at 3 (bkA 5 1))
								(iand (mpbird (Lsyl p4cL_storeCong ,(svr 3 1)) ,(outer 3 (bkA 5 2)))
									,(puts '(x2 y2 z2 r2)
										`(iand (mEqTrd ,(svr 7 2) (mEqTrd ,(outer 7 (bkA 5 3)) (sylc ir_pairEq ,(sv 7 4) (sylc ir_pairEq ,(sv 7 5) (sylc ir_pairEq ,(sv 7 6) (La1i mEqId))))))
											(iand (mpbird (bitrd (Lsyl p4cI_dirX ,(svr 7 4)) (Lsyl p4cI_dirR ,(svs 7 7))) ,(outer 7 (bkA 5 4)))
												(mpbird (bitrd (Lsyl p4cI_scF ,(svr 7 1)) (bitrd (Lsyl p4cI_scX ,(svr 7 4)) (bitrd (Lsyl p4cI_scY ,(svr 7 5)) (bitrd (Lsyl p4cI_scZ ,(svr 7 6)) (Lsyl p4cI_scR ,(svs 7 7)))))) ,(outer 7 (bkA 5 5)))))))))))))
		(theorem F p4cI_insUn ((L D J M T Q E class) (f a k x set))
			#"bk_node L J M T = ir_op f a k -> p4c_unary f -> a = ir_l1 x -> p4c_ucode f (p4c_xa L (bk_en L J M T) x) (p4c_ca L (bk_en L J M T)) Q E -> p4c_ins1 L D J M T Q E"
			(with-dummies (aux1 aux2 aux3 aux4)
				(bkE 4
					`(Lsyl orl
						,(puts '(f2 a2 k2)
							`(iand ,(node-at 3 (bkA 4 1))
								(orld (orrd (iand (mpbird (Lsyl p4cI_unF ,(svr 3 1)) ,(outer 3 (bkA 4 2)))
											,(puts '(x2)
												`(iand (mEqTrd ,(svr 4 2) (mEqTrd ,(outer 4 (bkA 4 3)) (sylc ir_pairEq ,(sv 4 4) (La1i mEqId))))
													(mpbird (bitrd (Lsyl p4cI_ucF ,(svr 4 1)) (Lsyl p4cI_ucX (Lsyl p4cLc_k_xa_2 ,(svr 4 4)))) ,(outer 4 (bkA 4 4))))))))))))))
		(theorem F p4cI_sLdR ((F A class)) #"pNat A -> bytes_seq (bk_eLd (p4c_ureg F) A) bk_ten"
			'(ax_mp tru @ casesd
				(exp @ exp @ mpbird (Lsyl wrW_seqCongM (Lsyl bkLc_k_bk_eLd_0 (Lsyl wr_iteT (Lsyl anr anl)))) (Lsyl bkI_sLdC anr))
				(exp @ exp @ mpbird (Lsyl wrW_seqCongM (Lsyl bkLc_k_bk_eLd_0 (Lsyl wr_iteF (Lsyl anr anl)))) (Lsyl bkI_sLdA anr))))
		(theorem F p4cI_sStC ((A class)) #"pNat A -> bytes_seq (bk_eSt x_rcx A) bk_ten"
			(iLdS 137 1))
		(theorem F p4cI_sStR ((F A class)) #"pNat A -> bytes_seq (bk_eSt (p4c_ureg F) A) bk_ten"
			'(ax_mp tru @ casesd
				(exp @ exp @ mpbird (Lsyl wrW_seqCongM (Lsyl bkLc_k_bk_eSt_0 (Lsyl wr_iteT (Lsyl anr anl)))) (Lsyl p4cI_sStC anr))
				(exp @ exp @ mpbird (Lsyl wrW_seqCongM (Lsyl bkLc_k_bk_eSt_0 (Lsyl wr_iteF (Lsyl anr anl)))) (Lsyl bkI_sStA anr))))
		(theorem F p4cI_sLoad8 () #"bytes_seq p4_eLoad8 bk_ten"
			(list 'ax_mp (iB 10) (list 'ax_mp (iB 4) (list 'ax_mp (iB 182) (list 'ax_mp (iB 15) 'bkI_e4Seq)))))
		(theorem F p4cI_sStore8 () #"bytes_seq p4_eStore8 bk_ten"
			(list 'ax_mp (iB 10) (list 'ax_mp (iB 4) (list 'ax_mp (iB 136) 'bkI_e3Seq))))
		(theorem F p4cI_sZx8 () #"bytes_seq p4_eZx8 bk_ten"
			(list 'ax_mp (iB 192) (list 'ax_mp (iB 182) (list 'ax_mp (iB 15) 'bkI_e3Seq))))
		(theorem F p4cI_sShl32 () #"bytes_seq p4_eShl32 bk_ten"
			(list 'ax_mp (iB 32) (list 'ax_mp (iB 225) (list 'ax_mp (iB 193) (list 'ax_mp (iB 72) 'bkI_e4Seq)))))
		(theorem F p4cI_seqIte ((p wff) (A B N class) (hA #"bytes_seq A N") (hB #"bytes_seq B N")) #"bytes_seq (wr_ite p A B) N"
			'(ax_mp tru @ casesd (exp @ mpbird (Lsyl wrW_seqCongM (Lsyl wr_iteT anr)) (La1i hA))
				(exp @ mpbird (Lsyl wrW_seqCongM (Lsyl wr_iteF anr)) (La1i hB))))
		(theorem F p4cI_sUop ((F class)) #"bytes_seq (p4c_uop F) bk_ten"
			(list 'p4cI_seqIte (list 'ax_mp (iB 32) 'bkI_sShr) '(p4cI_seqIte p4cI_sShl32 p4cI_sZx8)))
		(theorem F p4cI_sLoad64 () #"bytes_seq p4_eLoad64 bk_ten"
			(list 'ax_mp (iB 10) (list 'ax_mp (iB 4) (list 'ax_mp (iB 139) (list 'ax_mp (iB 72) 'bkI_e4Seq)))))
		(theorem F p4cI_sStore64 () #"bytes_seq p4_eStore64 bk_ten"
			(list 'ax_mp (iB 10) (list 'ax_mp (iB 4) (list 'ax_mp (iB 137) (list 'ax_mp (iB 72) 'bkI_e4Seq)))))
		(theorem F p4cI_sLdOp ((F class)) #"bytes_seq (p4c_ldOp F) bk_ten" '(p4cI_seqIte p4cI_sLoad64 p4cI_sLoad8))
		(theorem F p4cI_sStOp ((F class)) #"bytes_seq (p4c_stOp F) bk_ten" '(p4cI_seqIte p4cI_sStore64 p4cI_sStore8))
		(theorem F p4cI_wUn ((L D J M T class) (f a k x set) (q set))
			#"p4c_layout L D -> bk_node L J M T = ir_op f a k -> a = ir_l1 x -> p4c_unary f -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(with-dummies (aux1 aux2) (let* ((h (lambda (k) (iU (iH 5 k)))))
				(let ((P (lambda (i sq) (iPh1 (list 'Lsyl 'orr (iApp 'p4cI_insUn (h 2) (h 4) (h 3) (iOr 3 i iQE))) sq))))
					(iExps 5
						(iShape 3 (iH 5 5) (list 'sylc 'p4c_sizeUn (iH 5 2) (iH 5 4))
							(list (P 1 (list 'Lsyl 'p4cI_sLdR (iCaN (h 1) '(La1i pTheNat)))) (P 2 '(La1i p4cI_sUop))
								(P 3 (list 'Lsyl 'p4cI_sStR (iCaN (h 1) '(La1i bkI_enNat)))))))))))
		# Phase `i` of the guard, and its octets
		(define (gc-in i)
			(cond ((< i 5) (iOr 3 1 (iOr 5 (+ i 1) iQE))) ((< i 11) (iOr 3 2 (iOr 6 (- i 4) iQE))) (else (iOr 3 3 (iOr 5 (- i 10) iQE)))))
		(define (gc-seq XA HL)
			`((Lsyl bkI_sLdC ,XA) (La1i bkI_s63) (La1i bkI_sJz28) (La1i (ax_mp bkS_x0W bkI_sMvC)) (La1i bkI_sJmp) (Lsyl bkI_sLdC ,XA)
				(Lsyl bkI_sMvA ,HL) (La1i bkI_sSubAC) (La1i bkI_s63) (La1i (ax_mp bkI_w1 bkI_sMvA)) (La1i bkI_sSubAC) (La1i bkI_sJz28)
				(La1i (ax_mp bkS_x0W bkI_sMvC)) (La1i bkI_sJmp) (Lsyl bkI_sLdD ,XA) (Lsyl bkI_sLdC ,XA)))
		(define (map-from i f xs) (if (null? xs) '() (cons (f i (car xs)) (map-from (+ i 1) f (cdr xs)))))
		(define (w-byte ins size last)
			(let* ((h (lambda (k) (iU (iH 6 k)))) (XA (iCaN `(Lsyl p4c_okLayout ,(h 1)) '(La1i pTheNat)))
					(P (lambda (d sq) (iPh1 (list 'Lsyl 'orr (iApp ins (h 2) (h 3) (h 4) (h 5) d)) sq))))
				(iExps 6
					(iShape 18 (iH 6 6) size
						(append
							(map-from 0 (lambda (i sq) (P (iOr 3 1 (gc-in i)) sq))
								(gc-seq XA `(Lsyl p4cH_limWord (sylc p4cH_lenWord ,(h 1) (Lsyl anl ,(h 5))))))
							(map-from 2 (lambda (i sq) (P (iOr 3 i iQE) sq)) (last h XA)))))))
		(theorem F p4cI_wLoad ((L D J M T class) (f a k x y r q set))
			#"p4c_ok L D -> bk_node L J M T = ir_op f a k -> p4c_load f -> a = ir_l2 x y -> p4c_direct L D J M T x r -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				(w-byte 'p4cI_insLoad `(sylc p4c_sizeLoad ,(iH 6 2) ,(iH 6 3))
					(lambda (h XA) `((La1i p4cI_sLdOp) (Lsyl bkI_sStA ,(iCaN `(Lsyl p4c_okLayout ,(h 1)) '(La1i bkI_enNat))))))))
		(theorem F p4cI_wStore ((L D J M T class) (f a k x y z r q set))
			#"p4c_ok L D -> bk_node L J M T = ir_eff f a k -> p4c_store f -> a = ir_l3 x y z -> p4c_direct L D J M T x r -> word_below (p4c_size L J M T) q -> p4cI_W L D J M T q"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(w-byte 'p4cI_insStore `(sylc p4c_sizeStore ,(iH 6 2) ,(iH 6 3))
					(lambda (h XA) `((Lsyl bkI_sLdA ,XA) (La1i p4cI_sStOp))))))
		(theorem F p4cI_immM ((L D class) (f set) (bound h set)) #"f = ir_fMem h -> p4c_immV L D f (p4c_ha L D (p4c_hix D h))"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(Lsyl orr (!! put h2 (exp (iand (mEqTrd anr (Lsyl bkLc_k_ir_pair_1 (Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))
								(Lsyl p4cL_haCong (Lsyl p4cL_hixCong (Lsyl (bi2i mSetEq) (Lsyl eqcom anl))))))))))
		(theorem F p4cI_hixW ((L D class) (h set) (bound r set))
			#"p4c_ok L D -> E. r (word_below (p4_nh D) r /\ p4_handle D r = h) -> x_word (p4c_ha L D (p4c_hix D h))"
			(sElim '(r)
				'(mpbird (Lsyl hWordCong (Lsyl p4cL_haCong (bkS_Tsyl3 p4cH_hix (Lsyl p4cL_srcHeaps (Lsyl anl anl)) (Lsyl anl anr) (Lsyl anr anr))))
					(sylc p4cH_haWord anl (Lsyl anl anr)))))
		(theorem F p4cI_insEx ((L D class) (j M T q set) (bound e set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> word_below (p4c_size L j M T) q -> E. e (p4c_ins L D j M T q e /\ bytes_seq e bk_ten)"
			(let*
				((h (lambda (k) (if (= k 1) `(Lsyl p4c_okLayout ,(iH 5 1)) (iH 5 k)))) (g (lambda (n k) (sUp n (h k)))) (ok (lambda (n) (sUp n (iH 5 1))))
					(node '(Lsyl anr anl))
					# `A /\ E. .. B` with the variables eliminated, in the context of both
					(ex (lambda (vs p) `(bkL_cd (exp ,(sElim vs p)))))
					(ops (lambda (p) `(Lcom12 ,(sEexs '(f9 a9 k9) `(Lcom12 (bkL_cd (exp ,p)))))))
					(imm (lambda (vs v w) (sElim vs (iApp 'p4cI_wImm (g 3 1) (sUp 1 node) `(iand ,v (Lsyl anlr anr)) w (g 3 5)))))
					(const (lambda (or w) (imm '(l9) `(Lsyl p4cI_immC (,or (Lsyl anll anr))) `(Lsyl ,w (Lsyl anr anr)))))
					(bin (lambda (th) `(exp ,(iApp th (g 5 1) (sUp 3 node) '(Lsyl anl (Lsyl anr anl)) 'anr (g 5 5)))))
					(un (lambda (p) (ex '(x9) (iApp 'p4cI_wUn (g 4 1) (sUp 2 node) '(Lsyl anl anr) `(Lsyl ,p (Lsyl anr anl)) (g 4 5)))))
					(byte (lambda (vs th n nd)
							`(bkL_cd (exp (Lcom12 ,(sEexs vs `(Lcom12 (bkL_cd (exp (bkL_cd ,(sElim '(r9) `(Lsyl ax_1 ,(iApp th (ok n) nd '(Lsyl anr anll) '(Lsyl anr anl) 'anr (g n 5))))))))))))))
					(op0 (ops `(bkL_cd (exp (eord (eord (eord (eord (eord ,(const 'orld 'bkS_w1W) ,(const 'orrd 'bkS_w64W))
													,(ex '(x9 y9) `(Lmpd (Lsyl anr anl) (eord (eord (eord ,(bin 'p4cI_wEq) ,(bin 'p4cI_wAdd)) ,(bin 'p4cI_wSub)) ,(bin 'p4cI_wLt)))))
												,(imm '(v9 s9) '(Lsyl p4cI_immA (Lsyl anll anr)) (sApp 'p4cI_cvW (g 3 1) '(Lsyl anr anr))))
											,(imm '(h9 e9) '(Lsyl p4cI_immT (Lsyl anll anr)) (sApp 'p4cI_tixW (g 3 1) '(Lsyl anr anr))))
										,(iElimN '((e9) (x9 y9)) (iApp 'p4cI_wGet (g 4 1) (sUp 2 node) '(Lsyl anl anr) '(Lsyl anr anl) (g 4 5))))))))
					(eff0 (iElimN '((f9 a9 k9) (e9) (x9 y9 z9)) (iApp 'p4cI_wSet (g 3 1) '(Lsyl anr (Lsyl anl anl)) '(Lsyl anr anl) '(Lsyl anl anr) (g 3 5))))
					(op1 (ops `(bkL_cd (exp (eord (eord (eord ,(imm '(h9) '(Lsyl p4cI_immM (Lsyl anll anr)) (sApp 'p4cI_hixW (ok 3) '(Lsyl anr anr)))
												,(un '(eori (Lsyl orl orl) orr))) ,(un '(Lsyl orl orr)))
										,(byte '(x9 y9) 'p4cI_wLoad 5 (sUp 3 node)))))))
					(eff1 (ops (byte '(x9 y9 z9) 'p4cI_wStore 4 (sUp 2 node))))
					(br `(bkL_cd (exp ,(sElim '(x9 b9 c9) (iApp 'p4cI_wBr (g 2 1) (g 2 2) (g 2 3) '(Lsyl anr anl) '(Lsyl anl anr) (g 2 5))))))
					(end `(syl5 anl (eord ,(sElim '(x9) (iApp 'p4cI_wExit (g 1 1) '(Lsyl anl anr) (g 1 5))) ,(sElim '(x9 a9) (iApp 'p4cI_wJmp (g 1 1) '(Lsyl anl anr) (g 1 5)))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(iExps 5 (list 'Lmpd (iApp 'p4c_kind (list 'Lsyl 'anl (h 1)) (h 2) (h 3) (h 4))
							`(eord (eord (syl5 anl (eord (eord ,op0 ,eff0) (eord ,op1 ,eff1))) ,br) ,end))))))))

