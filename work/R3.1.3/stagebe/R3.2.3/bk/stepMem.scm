# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/stepMem.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk stepMem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk flow) F) R3.1.3/stagebe/R3.2.3/bk/flow:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk exec) F) R3.1.3/stagebe/R3.2.3/bk/exec:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk stepK) F) R3.1.3/stagebe/R3.2.3/bk/stepK:)
		(only (R3.2.3 a64 sem) bkM-add bkM-lt bkM-nat bkM-ne)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-c bkLc-cong)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk stepK) bkLc-tab) stepK:)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sElim)
		(only (R3.1.3 stagebe R3.2.3 bk flow) sNumNe)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE bkS_nApp))
	(export F bkP2-h bkP2-ph1 bkP2-nx bkP2-NX bkP2-NX%m bkP2-MK bkP2-MK%m bkP2-or bkP2-ins bkP2-cat bkP2-ex)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/stepMem"))
		# the lemma table of stepK
		(define bkLc-tab stepK:bkLc-tab)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/flow:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/exec:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/stepK:F)
		# Table `get` / `set` slots, helper prefix `bkP2_`
		# The slot of a phase of a `get` or a `set` node
		(theorem F bkP2_mcX ((L D N Y Q E Xc Yc class))
			#"Xc = Yc -> (bk_mcode L D N Xc Y Q E <-> bk_mcode L D N Yc Y Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'bk_mcode 3)))
		(theorem F bkP2_mcY ((L D N X Q E Xc Yc class))
			#"Xc = Yc -> (bk_mcode L D N X Xc Q E <-> bk_mcode L D N X Yc Q E)"
			(mm1-proof (bkLc-cong bkLc-tab 'bk_mcode 4)))
		(theorem F bkP2_insG ((L D J M T Q class) (bound f a k e x y set) (E (class x y)))
			#"bk_node L J M T = ir_op f a k -> f = ir_fGet e -> a = ir_l2 x y -> (bk_mcode L D (bk_en L J M T) x y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLdx)) \/ (Q = u8 /\ E = bk_eSt x_rax (bk_ca L (bk_en L J M T))) -> bk_ins L D J M T Q E"
			(mm1-proof
				(let*
					((G (lambda (p) (list 'Lsyl p '(Lsyl anr anr)))) (X8 '(Lsyl (bi2i mSetEq) (Lsyl anl anr)))
						(Y8 '(Lsyl (bi2i mSetEq) anl)))
					(let*
						((BODY
								(list 'iand (list 'mEqTrd (G (bkA 4 3)) (list 'opsSym (list 'sylc 'ir_pairEq X8 (list 'sylc 'ir_pairEq Y8 '(La1i mEqId))))) (list 'orrd (list 'Lsyl '(Lsyl orl (!! iex e)) (list 'iand (G (bkA 4 2)) (list 'mpbird (list 'oreqd (list 'oreqd (list 'bitrd (list 'Lsyl 'bkP2_mcX X8) (list 'Lsyl 'bkP2_mcY Y8)) 'biidd) 'biidd) (G (bkA 4 4)))))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
							(bkE 4
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand (bkA 4 1) (list 'orrd (list '!! 'put 'x8 (list 'exp (list '!! 'put 'y8 (list 'exp BODY)))))))))))))))))))
		(theorem F bkP2_insS ((L D J M T Q class) (bound f a k e x y z set) (E (class x y z)))
			#"bk_node L J M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> (bk_mcode L D (bk_en L J M T) x y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLd x_rax (bk_xa L (bk_en L J M T) z))) \/ (Q = u8 /\ E = bk_eStx) -> bk_ins L D J M T Q E"
			(mm1-proof
				(let*
					((G (lambda (p) (list 'Lsyl p '(Lsyl anr (Lsyl anr anr)))))
						(X8 '(Lsyl (bi2i mSetEq) (Lsyl anl (Lsyl anr anr))))
						(Y8 '(Lsyl (bi2i mSetEq) (Lsyl anl anr))) (Z8 '(Lsyl (bi2i mSetEq) anl)))
					(let*
						((BODY
								(list 'iand (list 'mEqTrd (G (bkA 4 3)) (list 'opsSym (list 'sylc 'ir_pairEq X8 (list 'sylc 'ir_pairEq Y8 (list 'sylc 'ir_pairEq Z8 '(La1i mEqId)))))) (list 'mpbird (list 'oreqd (list 'oreqd (list 'bitrd (list 'Lsyl 'bkP2_mcX X8) (list 'Lsyl 'bkP2_mcY Y8)) (list 'aneq2d (list 'Lsyl 'Teqeq2 (list 'Lsyl 'bkLc_k_bk_eLd_1 (list 'Lsyl 'bkLc_k_bk_xa_2 Z8))))) 'biidd) (G (bkA 4 4))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
							(bkE 4
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (list 'iand (bkA 4 1) (list 'Lsyl '(!! iex e) (list 'iand (bkA 4 2) (list '!! 'put 'x8 (list 'exp (list '!! 'put 'y8 (list 'exp (list '!! 'put 'z8 (list 'exp BODY))))))))))))))))))))))
		# The arguments of a table `get` node
		(theorem F bkP2_argY ((L J M T X Y Y2 class))
			#"Y = Y2 -> (bk_arg L J M T X Y <-> bk_arg L J M T X Y2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
					(bkLc-cong bkLc-tab 'bk_arg 5))))
		(theorem F bkP2_getA ((L D class) (J M T f a k e x y set))
			#"bk_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_op f a k -> f = ir_fGet e -> a = ir_l2 x y -> paLT (bk_en L J M T) bk_fs /\ (bk_arg L J M T x (ir_tTable ir_w64 e) /\ bk_arg L J M T y (ir_tWord ir_w64))"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 7 n))))
					(let*
						((FE
								(bkS_nApp 'bkS_fokE (list (bkS_nApp 'bkS_fopOk (list (h 1) (h 2) (h 3) (h 4) (h 5))) (h 5)))))
						(let*
							((U (lambda (x) (list 'Lsyl x 'anl))) (E9 '(Lsyl anr anl)) (A9 '(Lsyl anl anr))
								(AR '(Lsyl anr anr)))
							(let*
								((ee (list 'sylc '(bkS_fhdEq ir_n7IsSet ir_setIsSet ir_setIsSet) E9 (U (U (h 6))))) (xy (list 'Lsyl 'ir_catL2E (list 'sylc 'ir_eqtr3 A9 (U (U (h 7)))))))
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkLc-c bkLc-tab '(ir_tTable (ir_w64) (cv e9)) (list (list 'e9 ee))) (lambda (%v1) (tac-return (list 'Lsyl 'bkP2_argY %v1)))) (lambda (%v2) (tac-return (list 'bitrd (list 'Lsyl 'bkS_fargCong (list 'Lsyl 'anl xy)) %v2)))) (lambda (%v3) (tac-return (list 'mpbid %v3 (list 'Lsyl 'anl AR))))) (lambda (%v4) (tac-return (list 'iand %v4 (list 'mpbid (list 'Lsyl 'bkS_fargCong (list 'Lsyl 'anr xy)) (list 'Lsyl 'anr AR)))))) (lambda (%v5) (tac-return (list 'exp %v5)))) (lambda (%v6) (tac-return (list '!! 'opsElim 'y9 %v6)))) (lambda (%v7) (tac-return (list '!! 'opsElim 'x9 %v7)))) (lambda (%v8) (tac-return (list 'exp %v8)))) (lambda (%v9) (tac-return (list 'bkL_cd %v9)))) (lambda (%v10) (tac-return (list '!! 'opsElim 'e9 %v10)))) (lambda (%v11) (tac-return (list 'Lmpd (bkS_nApp 'bkS_fokSGet (list (h 6) (list 'Lsyl 'anr FE))) %v11)))) (lambda (%v12) (tac-return (list 'iand (list 'Lsyl 'anl FE) %v12)))) (lambda (%v13) (tac-return (bkE 7 %v13)))) (lambda (%v14) (refine %v14)))))))))
		# The node shape of a table-access phase: the slot of a check phase, the size, the argument types, a phase from parts
		(theorem F bkP2_insM ((L D J M T Q class) (bound f a k e x y z set) (E (class x y)))
			#"bk_mcode L D (bk_en L J M T) x y Q E -> (bk_node L J M T = ir_op f a k /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L J M T = ir_eff f a k /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_ins L D J M T Q E"
			(list 'eord
				(list 'exp
					(bkS_nApp 'bkP2_insG
						(list '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anrr anr) '(Lsyl orl (Lsyl orl anl)))))
				(list '!! 'opsElim 'z
					(list 'exp
						(bkS_nApp 'bkP2_insS
							(list '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anrr anr) '(Lsyl orl (Lsyl orl anl))))))))
		(theorem F bkP2_size ((L J M T class) (bound f a k e x y z set))
			#"(bk_node L J M T = ir_op f a k /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L J M T = ir_eff f a k /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_size L J M T = Tb1 u4"
			'(eori (Lsyl bk_sizeGet @ mEqTrd anl (bkS_n3Eq (Lsyl anl anr) (La1i mEqId) (La1i mEqId)))
				(!! eex z @ Lsyl bk_sizeSet anl)))
		(theorem F bkP2_args ((L D class) (J M T set) (bound f a k e x y z set))
			#"bk_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> (bk_node L J M T = ir_op f a k /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L J M T = ir_eff f a k /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> ~ paLT bk_fs (bk_en L J M T) /\ (bk_arg L J M T x (ir_tTable ir_w64 e) /\ bk_arg L J M T y (ir_tWord ir_w64))"
			(mm1-proof
				(let* ((h (lambda (n) (list 'Lsyl (bkA 4 n) 'anl))))
					(let*
						((GA
								(bkS_nApp 'bkP2_getA (list (h 1) (h 2) (h 3) (h 4) '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anrr anr))))
							(SA
								(bkS_nApp 'bkS_fsetA (list (h 1) (h 2) (h 3) (h 4) '(mEqTrd (Lsyl anl anr) (bkS_n3Eq (Lsyl anrl anr) (Lsyl anrr anr) (La1i mEqId)))))))
						(refine
							(bkE 4
								(list 'eord (list 'exp (list 'iand (list 'sylc 'bkK_asym '(La1i bkS_enNat) (list 'Lsyl 'anl GA)) (list 'Lsyl 'anr GA))) (list '!! 'opsElim 'z (list 'exp (list 'iand (bkS_nApp 'bkS_fenTab (list (h 1) (h 2) (h 3) (h 4) (list 'Lsyl 'anl SA))) (list 'iand (list 'Lsyl 'anl SA) (list 'Lsyl 'anrl SA))))))))))))
		(theorem F bkP2_mk
			((L D class) (c0 set) (J M T Q class) (r m set) (bound f a k e x y z g w s vt vi q t u set))
			#"(bk_node L J M T = ir_op f a k /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L J M T = ir_eff f a k /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 J M T g w s m -> ir_look g x vt -> ir_look g y vi -> (Q = mz \/ (Q = u1 /\ x_reg r x_rcx = vi) \/ (Q = u2 /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (bk_ncell D))) /\ (vi = pAdd (pMul q (bk_ncell D)) t /\ x_reg r x_rcx = q))) \/ Q = Tb1 u1 \/ (Q = u4 /\ x_reg r x_rcx = mz) \/ (paLT vi (bk_ncell D) /\ (Q = Tb1 u2 \/ (Q = Tb0 (Tb1 u1) /\ x_reg r x_rcx = vi) \/ ((x_reg r x_rcx = vi /\ x_reg r x_rdx = bk_ta L D (bk_tix D vt)) /\ (Q = Tb1 (Tb1 u1) \/ (Q = u8 /\ (f = ir_fGet e /\ E. u (table_cell w vt vi u /\ x_reg r x_rax = bk_enc L D e u) \/ E. z E. u ((a = ir_l3 x y z /\ ir_look g z u) /\ x_reg r x_rax = bk_enc L D e u)))))))) -> bk_phMem L D c0 J M T Q r m"
			(bkE 5
				(list 'Lsyl '(!! iex f)
					(list 'Lsyl '(!! iex a)
						(list 'Lsyl '(!! iex k)
							(list 'Lsyl '(!! iex e) (list 'Lsyl '(!! iex x) (list 'Lsyl '(!! iex y) (list 'Lsyl '(!! iex g) (list 'Lsyl '(!! iex w) (list 'Lsyl '(!! iex s) (list 'Lsyl '(!! iex vt) (list 'Lsyl '(!! iex vi) (list 'iand (list 'iand (bkA 5 1) (bkA 5 2)) (list 'iand (list 'iand (bkA 5 3) (bkA 5 4)) (bkA 5 5))))))))))))))))
		# The next phase `C + 1` of the node is the phase of the next slot
		(theorem F bkP2_next ((L D class) (c0 r m k j M T q set) (C C1 class))
			#"bk_src L D -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (bk_size L j M T) -> bk_phMem L D c0 j M T C1 r m -> bk_ph L D c0 (ms k) r m"
			(mm1-proof
				(let* ((h (lambda (n) (list 'Lsyl (bkA 9 n) 'anl))) (qe 'anrr))
					(let* ((nq (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (h 6))))
						(let*
							((IP (bkS_nApp 'bk_idxPlus (list (h 1) (list 'Lsyl 'anl (h 3)) (list 'Lsyl 'anr (h 3)) (h 4) nq '(La1i tu1)))))
							(let*
								((KE (list 'mEqTrd (list 'opsSym (list 'bkS_nadd1 (list 'mpbird (list 'Lsyl 'bNatCong (h 2)) '(La1i (bkS_TaddNat bkS_sumNat))))) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 2)) (list 'mEqTrd (list 'opsSym IP) (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_idx_4 (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 5)) (h 7))) (list 'Lsyl 'bkLc_k_bk_idx_4 (list 'opsSym qe))))))))
								(refine (bkE 9 (list '!! 'opsUseNat 'q2 (list 'mpbid (list 'Lsyl 'bNatCong (bkA 9 7)) (list 'sylc 'pAddNat (bkA 9 6) '(La1i tu1))) (bkS_nApp 'bkK_phMemI (list KE (list 'iand (h 3) (list 'iand (h 4) (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL qe) (h 8))))) (list 'mpbird (list 'Lsyl 'bkK_k_bk_phMem_6 qe) (h 9)))))))))))))
		# The phase `C + N` of the node is that of the slot `N` later
		(theorem F bkP2_plus ((L D class) (c0 r m k j M T q set) (C N C1 class))
			#"bk_src L D -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pNat N -> pAdd C N = C1 -> paLT C1 (bk_size L j M T) -> paLT (pAdd k N) (bk_total L) /\ (bk_phMem L D c0 j M T C1 r m -> bk_ph L D c0 (pAdd k N) r m)"
			(mm1-proof
				(let* ((h (lambda (n) (list 'Lsyl (bkA 9 n) 'anl))) (qe 'anrr))
					(let* ((nq (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (h 6))))
						(let*
							((IP (bkS_nApp 'bk_idxPlus (list (h 1) (list 'Lsyl 'anl (h 3)) (list 'Lsyl 'anr (h 3)) (h 4) nq (h 7)))))
							(let*
								((KE (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 2)) (list 'mEqTrd (list 'opsSym IP) (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_idx_4 (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 5)) (h 8))) (list 'Lsyl 'bkLc_k_bk_idx_4 (list 'opsSym qe)))))) (WQ (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL qe) (h 9)))))
								(let* ((IL (bkS_nApp 'bk_idxLt (list (h 1) (list 'Lsyl 'anl (h 3)) (list 'Lsyl 'anr (h 3)) (h 4) WQ)))) (refine (bkE 9 (list '!! 'opsUseNat 'q2 (list 'mpbid (list 'Lsyl 'bNatCong (bkA 9 8)) (list 'sylc 'pAddNat (bkA 9 6) (bkA 9 7))) (list 'iand (list 'mpbird (list 'Lsyl 'word_ltCongL KE) (list 'Lsyl 'anr IL)) (list 'exp (bkS_nApp 'bkK_phMemI (list (list 'Lsyl KE 'anl) (list 'Lsyl (list 'iand (h 3) (list 'iand (h 4) WQ)) 'anl) (list 'mpbird (list 'Lsyl 'bkK_k_bk_phMem_6 (list 'Lsyl qe 'anl)) 'anr)))))))))))))))
		# A declared table cell is in the memory at its data cell
		(theorem F bkP2_cellRd ((L D class) (w m e vt vi set) (bound r u set))
			#"bk_src L D -> bk_world L D w m -> word_below (bk_nt D) r -> bk_th D r = vt -> bk_te D r = e -> paLT vi (bk_ncell D) -> E. u (table_cell w vt vi u /\ a64_rd m (bk_ca L (pAdd bk_fs (pAdd (pMul r (bk_ncell D)) vi))) (bk_enc L D e u))"
			(mm1-proof
				(let* ((G '(Lsyl anl anl)) (I '(Lsyl anr anl)))
					(let* ((H (lambda (k) (list 'Lsyl (bkA 6 k) G))))
						(let*
							((h1vt (list 'mEqTrd '(Lsyl anll anr) (H 4)))
								(y1e (list 'mEqTrd '(Lsyl anl (Lsyl anrl anr)) (H 5))))
							(let*
								((cellvt (list 'mpbid (list 'sylc 'bkS_wCellCong (list 'Lsyl '(bi1i mSetEq) h1vt) I) '(Lsyl anlr anr))))
								(let* ((PUT (list '!! 'put 'u (list 'exp (list 'iand (list 'mpbird '(Lsyl bkS_bcellX anl) (list 'Lsyl cellvt 'anr)) (list 'mpbid (list 'bkS_frdD (list 'Lsyl 'bkLc_k_bk_ca_1 (list 'Lsyl 'Taddeq2 (list 'Lsyl 'Taddeq2 (list 'Lsyl '(bi2i mSetEq) (list 'Lsyl I 'anr))))) (list 'mEqTrd (list 'Lsyl 'bkS_fencCong (list 'Lsyl y1e 'anr)) (list 'Lsyl 'bkS_fencCongX '(opsSym (Lsyl (bi2i mSetEq) anl))))) '(Lsyl anrr (Lsyl anr anr)))))))) (let* ((H2 (lambda (k) (list 'Lsyl (bkA 6 k) 'anl)))) (let* ((pi9 (list 'mpbird '(Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anr)) (H2 6)))) (let* ((wbI (list 'iand (list 'sylc 'bkS_fltFin pi9 '(La1i pTheNat)) pi9))) (let* ((W (list 'Lmpd wbI (list 'Lmpd (H2 3) (list 'Lsyl 'eal (list 'Lsyl 'eal (H2 2))))))) (with-dummies (aux1 aux2 aux3) (bkE 6 (list 'Lmpd (list 'La1i '(! bkS_Lcp vi i9)) (sElim '(i9) (list 'Lmpd W (sElim '(x1 h1 y1) PUT)))))))))))))))))
		# The table address plus eight times the index is the cell's address
		(theorem F bkP2_cellAddr ((L D class) (i set) (bound r set))
			#"bk_ok L D -> word_below (bk_nt D) r -> pNat i -> paLT i (bk_ncell D) -> a64_wrap (pAdd (bk_ta L D r) (pMul u8 i)) = bk_ca L (pAdd bk_fs (pAdd (pMul r (bk_ncell D)) i))"
			(mm1-proof
				(let*
					((nN '(La1i pTheNat)) (nr (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (bkA 4 2))))
						(ni (bkA 4 3)) (nfs '(La1i tu40)) (n8 '(La1i tu8)))
					(let* ((nRN (list 'sylc 'pMulNat nr nN)) (nA0 '(La1i (ax_mp bkS_sumNat bk_addrNat))))
						(let* ((nC (list 'sylc 'pAddNat nfs nRN)) (nRNI (list 'sylc 'pAddNat nRN ni)))
							(let*
								((EQ (list 'mEqTrd (list 'Daddass nA0 (list 'sylc 'pMulNat n8 nC) (list 'sylc 'pMulNat n8 ni)) (list 'mEqTrd (list 'Lsyl 'Taddeq2 (list 'opsSym (list 'Dmuladd n8 nC ni))) (list 'Lsyl 'Taddeq2 (list 'Lsyl 'Tmuleq2 (list 'Daddass nfs nRN ni)))))) (CL (bkS_nApp 'bkK_caLt (list (bkA 4 1) (list 'sylc 'pAddNat nfs nRNI) (bkS_nApp 'wrW_ltAddL (list nRNI nfs (bkS_nApp 'bkS_fcellLt (list nN (list 'Lsyl 'anl (bkA 4 2)) (list 'Lsyl 'anr (bkA 4 2)) ni (bkA 4 4)))))))))
								(let* ((W (list 'sylc 'bkK_31w (list 'Lsyl 'anl CL) (list 'Lsyl 'anr CL)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21) (bkE 4 (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong EQ) (list 'sylc 'bkM_wrapId (list 'Lsyl 'anl W) (list 'Lsyl 'anr W))))))))))))
		# The phases. Hypotheses: 1 ok, 2 configuration, 3 state, 4 memory, 5 rip, 6 slot index, 7-8 position, 9 node shape,
		# 10 here, 11-12 argument values, then the phase
		(define (bkP2-h n k) (bkA n k))
		(define bkP2-ph1 '(Lsyl orl (Lsyl orl (Lsyl orl (Lsyl orl orr)))))
		# `(bkP2-nx n C C1 ph)`: the next slot's phase `C1` from the phase-`C` equation (hypothesis 13) and `ph: phMem C1`
		(define (bkP2-nx n c c1 ph)
			(bkS_nApp 'bkP2_next
				(list (list 'Lsyl 'anl (bkA n 1)) (bkA n 6) (bkA n 7) (list 'Lsyl 'anl (bkA n 8)) (bkA n 13)
					(list 'La1i (bkM-nat c)) (list 'La1i (bkM-add c 1))
					(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkP2_size (bkA n 9)))
						(list 'La1i (bkM-lt (+ c 1) 9))) ph)))
		(theorem F bkP2_q0 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = mz -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 13 k))))
					(let*
						((AR
								(bkS_nApp 'bkP2_args (list (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) (h 9)))))
						(let*
							((XA (bkS_nApp 'bkK_xaLt (list (h 1) (list 'Lsyl 'anrr AR) (list 'Lsyl 'anl AR))))
								(INS (bkS_nApp 'bkP2_insM (list (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl (list 'iand (h 13) '(La1i mEqId)))))))) (h 9)))))
							(let* ((U (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))))
								(let* ((XV (bkS_nApp 'bkK_argW (list (U (h 10)) (U (list 'Lsyl 'anrr AR)) (U (h 12)) 'anlr)))) (let* ((PH (bkS_nApp 'bkP2_mk (list (U (h 9)) (U (h 10)) (U (h 11)) (U (h 12)) (list 'Lsyl bkP2-ph1 (list 'iand '(La1i mEqId) (list 'mEqTrd '(Lsyl anl anr) XV))))))) (let* ((NX (bkS_nApp 'bkP2_next (list (U (list 'Lsyl 'anl (h 1))) (U (h 6)) (U (h 7)) (U (list 'Lsyl 'anl (h 8))) (U (h 13)) (list 'La1i (bkM-nat 0)) (list 'La1i (bkM-add 0 1)) (U (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkP2_size (h 9))) (list 'La1i (bkM-lt 1 9)))) PH)))) (with-dummies (aux1 aux2 aux3 aux4) (bkE 13 (bkS_nApp 'bkK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) INS (h 4) (list 'La1i (list 'iani 'tu1 (bkM-lt 1 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp NX)))))))))))))))))
		# the next slot's phase `c + 1` from `ph: phMem (c + 1)`, under the lift `U` of the `n` hypotheses
		(define (bkP2-NX n U c ph)
			(bkS_nApp 'bkP2_next
				(list (U (list 'Lsyl 'anl (bkA n 1))) (U (bkA n 6)) (U (bkA n 7))
					(U (list 'Lsyl 'anl (bkA n 8))) (U (bkA n 13)) (list 'La1i (bkM-nat c))
					(list 'La1i (bkM-add c 1))
					(U
						(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkP2_size (bkA n 9)))
							(list 'La1i (bkM-lt (+ c 1) 9)))) ph)))
		(define (bkP2-NX%m n U c ph)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 1)))
						(lambda (%v15)
							(tac-bind (mm1-call U (bkA n 6))
								(lambda (%v16) (tac-bind (mm1-call U (bkA n 7)) (lambda (%v17) (tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 8))) (lambda (%v18) (tac-bind (mm1-call U (bkA n 13)) (lambda (%v19) (tac-bind (mm1-call U (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkP2_size (bkA n 9))) (list 'La1i (bkM-lt (+ c 1) 9)))) (lambda (%v20) (tac-return (list %v15 %v16 %v17 %v18 %v19 (list 'La1i (bkM-nat c)) (list 'La1i (bkM-add c 1)) %v20 ph))))))))))))))
					(lambda (%v21) (tac-return (bkS_nApp 'bkP2_next %v21))))))
		# `(bkP2-MK n U ph)`: the phase from the parts and the phase disjunct `ph`
		(define (bkP2-MK n U ph)
			(bkS_nApp 'bkP2_mk (list (U (bkA n 9)) (U (bkA n 10)) (U (bkA n 11)) (U (bkA n 12)) ph)))
		(define (bkP2-MK%m n U ph)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (bkA n 9))
						(lambda (%v22)
							(tac-bind (mm1-call U (bkA n 10))
								(lambda (%v23) (tac-bind (mm1-call U (bkA n 11)) (lambda (%v24) (tac-bind (mm1-call U (bkA n 12)) (lambda (%v25) (tac-return (list %v22 %v23 %v24 %v25 ph))))))))))
					(lambda (%v26) (tac-return (bkS_nApp 'bkP2_mk %v26))))))
		(define (bkP2-or ds p) (if (mm1-null? ds) p (list 'Lsyl (car ds) (bkP2-or (cdr ds) p))))
		(define (bkP2-ins n path leaf) (bkS_nApp 'bkP2_insM (list (bkP2-or path leaf) (bkA n 9))))
		(theorem F bkP2_q1 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = u1 -> x_reg r x_rcx = vi -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 14 k))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((OKD
								(list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anl (h 1))))))))
						(let*
							((PH (bkP2-MK 14 U (bkP2-or '(orl orl orl orr) (list 'iand '(La1i mEqId) (list 'Lsyl '(!! iex q2) (list 'Lsyl '(!! iex t2) (list 'iand (list 'iand '(Lsyl anll anr) (list 'iand '(Lsyl anrl (Lsyl anl anr)) '(Lsyl anrr (Lsyl anl anr)))) (list 'iand (list 'mEqTrd (list 'opsSym (U (h 14))) '(Lsyl anrl anr)) '(Lsyl anll (Lsyl anrr anr)))))))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23)
								(bkE 14 (bkS_nApp 'bkK_shr (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP2-ins 14 '(orl orl orl orl orl orr) (list 'iand (h 13) '(La1i mEqId))) (h 4) (list 'Lsyl 'anll OKD) (list 'bkS_Tsyl3 'ordTrans (list 'Lsyl 'anll OKD) (list 'Lsyl 'anlr OKD) (list 'La1i (bkM-lt 32 64))) (list '!! 'iald 'r2 (list '!! 'iald 'q2 (list '!! 'iald 't2 (list 'exp (bkP2-NX 14 U 1 PH))))))))))))))
		(theorem F bkP2_vi ((D class) (r vi set) (bound q3 t3 set))
			#"x_reg r x_rcx = mz -> E. q3 E. t3 ((pNat q3 /\ (pNat t3 /\ paLT t3 (bk_ncell D))) /\ (vi = pAdd (pMul q3 (bk_ncell D)) t3 /\ x_reg r x_rcx = q3)) -> paLT vi (bk_ncell D)"
			(mm1-proof
				(let* ((P 'anr) (B 'anl))
					(let*
						((T3N (list 'Lsyl 'anl (list 'Lsyl 'anr (list 'Lsyl 'anl P))))
							(T3L (list 'Lsyl 'anr (list 'Lsyl 'anr (list 'Lsyl 'anl P)))))
						(let* ((Q30 (list 'mEqTrd (list 'opsSym (list 'Lsyl 'anr (list 'Lsyl 'anr P))) B)))
							(let*
								((VIEQ (list 'mEqTrd (list 'Lsyl 'anl (list 'Lsyl 'anr P)) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq1 Q30)) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Dmul01 (list 'sylc 'bkS_nltNat T3N T3L))) (list 'Dadd01 T3N))))))
								(refine (list 'Lsyl 'bkK_al2exx (list '!! 'iald 'q3 (list '!! 'iald 't3 (list 'exp (list 'mpbird (list 'Lsyl 'word_ltCongL VIEQ) T3L))))))))))))
		(theorem F bkP2_q2
			((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi q3 t3 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = u2 -> E. q3 E. t3 ((pNat q3 /\ (pNat t3 /\ paLT t3 (bk_ncell D))) /\ (vi = pAdd (pMul q3 (bk_ncell D)) t3 /\ x_reg r x_rcx = q3)) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 14 k))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((PL
								(bkS_nApp 'bkP2_plus (list (list 'Lsyl 'anl (h 1)) (h 6) (h 7) (list 'Lsyl 'anl (h 8)) (h 13) (list 'La1i (bkM-nat 2)) (list 'La1i (bkM-nat 3)) (list 'La1i (bkM-add 2 3)) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkP2_size (h 9))) (list 'La1i (bkM-lt 5 9)))))))
						(let* ((VI (list 'sylc 'bkP2_vi 'anr (U (h 14)))))
							(let*
								((PH5 (bkP2-MK 14 U (list 'Lsyl 'orr (list 'iand VI '(Lsyl orl (Lsyl orl (La1i mEqId))))))) (PH3 (bkP2-MK 14 U (bkP2-or '(orl orl orr) '(La1i mEqId)))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkE 14 (bkS_nApp 'bkK_jrcxz (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP2-ins 14 '(orl orl orl orl orr) (list 'iand (h 13) '(La1i mEqId))) (h 4) (list 'Lsyl 'anl PL) (list 'exp (list 'mpd PH5 (U (list 'Lsyl 'anr PL)))) (list 'exp (bkP2-NX 14 U 2 PH3))))))))))))
		(theorem F bkP2_q3 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = Tb1 u1 -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 13 k))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((PH (bkP2-MK 13 U (bkP2-or '(orl orr) (list 'iand '(La1i mEqId) '(Lsyl anl anr))))))
						(with-dummies (aux1 aux2 aux3 aux4)
							(bkE 13
								(bkS_nApp 'bkK_movI (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP2-ins 13 '(orl orl orl orr) (list 'iand (h 13) '(La1i mEqId))) (h 4) '(La1i tu1) (list 'La1i (bkM-lt 1 16)) '(La1i entryZeroWord) (list '!! 'iald 'r2 (list 'exp (bkP2-NX 13 U 3 PH)))))))))))
		(theorem F bkP2_q4 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> q = u4 -> x_reg r x_rcx = mz -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 11 k))))
					(refine
						(bkE 11
							(bkS_nApp 'bkK_jmpDead
								(list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkS_nApp 'bkP2_insM (list (bkP2-or '(orl orl orr) (list 'iand (h 10) '(La1i mEqId))) (h 9))) (h 4) (h 11))))))))
		(theorem F bkP2_q5 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = Tb1 u2 -> paLT vi (bk_ncell D) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 14 k))) (U (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))))
					(let*
						((AR
								(bkS_nApp 'bkP2_args (list (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) (h 9)))))
						(let*
							((XA (bkS_nApp 'bkK_xaLt (list (h 1) (list 'Lsyl 'anrr AR) (list 'Lsyl 'anl AR)))))
							(let*
								((XV (bkS_nApp 'bkK_argW (list (U (h 10)) (U (list 'Lsyl 'anrr AR)) (U (h 12)) 'anlr))))
								(let* ((PH (bkP2-MK 14 U (list 'Lsyl 'orr (list 'iand (U (h 14)) (list 'Lsyl 'orl (list 'Lsyl 'orr (list 'iand '(La1i mEqId) (list 'mEqTrd '(Lsyl anl anr) XV))))))))) (with-dummies (aux1 aux2 aux3 aux4) (bkE 14 (bkS_nApp 'bkK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP2-ins 14 '(orl orr) (list 'iand (h 13) '(La1i mEqId))) (h 4) (list 'La1i (list 'iani 'tu1 (bkM-lt 1 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (bkP2-NX 14 U 5 PH))))))))))))))))
		(theorem F bkP2_q6 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = Tb0 (Tb1 u1) -> paLT vi (bk_ncell D) -> x_reg r x_rcx = vi -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 15 k))) (U (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))))
					(let*
						((AR
								(bkS_nApp 'bkP2_args (list (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) (h 9)))))
						(let*
							((XA (bkS_nApp 'bkK_xaLt (list (h 1) (list 'Lsyl 'anrl AR) (list 'Lsyl 'anl AR)))))
							(let*
								((XV (bkS_nApp 'bkK_argT (list (U (h 10)) (U (list 'Lsyl 'anrl AR)) (U (h 11)) 'anlr))))
								(let* ((RCX (list 'mEqTrd (bkS_nApp 'bkK_movO (list '(La1i tu1) 'anr (list 'La1i (bkM-ne 1 2)))) (U (h 15)))) (RDX (list 'mEqTrd '(Lsyl anl anr) XV))) (let* ((PH (bkP2-MK 15 U (list 'Lsyl 'orr (list 'iand (U (h 14)) (list 'Lsyl 'orr (list 'iand (list 'iand RCX RDX) '(Lsyl orl (La1i mEqId))))))))) (with-dummies (aux1 aux2 aux3 aux4) (bkE 15 (bkS_nApp 'bkK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP2-ins 15 '(orr) (list 'iand (h 13) '(La1i mEqId))) (h 4) (list 'La1i (list 'iani 'tu2 (bkM-lt 2 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (bkP2-NX 15 U 6 PH)))))))))))))))))
		(theorem F bkP2_q7g ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = Tb1 (Tb1 u1) -> paLT vi (bk_ncell D) -> x_reg r x_rcx = vi -> x_reg r x_rdx = bk_ta L D (bk_tix D vt) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y)) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 17 k))) (V (lambda (x) (list 'Lsyl x 'anl))))
					(let* ((UU (lambda (x) (V (V (list 'Lsyl x '(Lsyl anl anl)))))))
						(let*
							((AR (bkS_nApp 'bkP2_args (list (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) (h 9)))))
							(let*
								((HND (bkS_nApp 'bkS_fgetH (list (h 10) (list 'Lsyl 'anrl AR) (h 11)))) (NVI (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (bkS_nApp 'bkS_fwordArg (list (h 10) (list 'Lsyl 'anrr AR) (h 12)))))) (MOV (V (V 'anr))))
								(let* ((CR (bkS_nApp 'bkP2_cellRd (list (V (list 'Lsyl (list 'Lsyl 'anl (h 1)) '(Lsyl anl anl))) (V (list 'Lsyl (list 'Lsyl 'anrr (h 10)) '(Lsyl anl anl))) '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anrr anr) (V (list 'Lsyl (h 14) '(Lsyl anl anl)))))) (TIX (bkS_nApp 'bkS_ftix (list (UU (list 'Lsyl 'anl (h 1))) (V '(Lsyl anl anr)) (V '(Lsyl anrl anr)))))) (let* ((ADDR (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'sylc 'pAddEq (UU (h 16)) (list 'Lsyl 'Tmuleq2 (UU (h 15))))) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Lsyl 'Taddeq1 (list 'Lsyl 'bkLc_k_bk_ta_2 TIX))) (bkS_nApp 'bkP2_cellAddr (list (UU (h 1)) (V '(Lsyl anl anr)) (UU NVI) (UU (h 14)))))))) (let* ((XEQ (list 'sylc 'bk_rdFun (list 'mpbid (list 'bkS_frdD ADDR '(La1i mEqId)) (V (V 'anlr))) '(Lsyl anr anr)))) (let* ((RCX (list 'mEqTrd (bkS_nApp 'bkK_movO (list '(La1i tu1) MOV (list 'La1i (bkM-ne 1 0)))) (UU (h 15)))) (RDX (list 'mEqTrd (bkS_nApp 'bkK_movO (list '(La1i tu2) MOV (list 'La1i (bkM-ne 2 0)))) (UU (h 16)))) (RAX (list 'mEqTrd (list 'Lsyl 'anl MOV) XEQ))) (let* ((PH (bkP2-MK 17 UU (list 'Lsyl 'orr (list 'iand (UU (h 14)) (list 'Lsyl 'orr (list 'iand (list 'iand RCX RDX) (list 'Lsyl 'orr (list 'iand '(La1i mEqId) (list 'Lsyl 'orl (list 'iand (UU (list 'Lsyl 'anrl (h 17))) (list 'Lsyl '(!! iex u) (list 'iand '(Lsyl anl anr) RAX))))))))))))) (with-dummies (aux1 aux2 aux3) (bkE 17 (bkS_nApp 'bkK_ldx (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkS_nApp 'bkP2_insG (list (list 'Lsyl 'anl (h 17)) (list 'Lsyl 'anrl (h 17)) (list 'Lsyl 'anrr (h 17)) (bkP2-or '(orl orr) (list 'iand (h 13) '(La1i mEqId))))) (h 4) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (list 'Lmpd (list 'Lsyl HND '(Lsyl anl anl)) (sElim '(r9) (list 'Lmpd CR (sElim '(u) (bkP2-NX 17 UU 7 PH))))))))))))))))))))))))
		# Phase 8 ends the node: the next slot is phase 0 of the next node
		(theorem F bkP2_fin ((L D class) (c0 r m2 k j M T q g2 w2 s2 set))
			#"bk_ok L D -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = u8 -> bk_size L j M T = Tb1 u4 -> bk_isOp (bk_node L j M T) \/ bk_isEff (bk_node L j M T) -> bk_here L D c0 j (bk_fwM M T) (bk_fwT T) g2 w2 s2 m2 -> bk_ph L D c0 (ms k) r m2"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 8 n))))
					(let*
						((src (list 'Lsyl 'anl (h 1))) (wj (list 'Lsyl 'anl (h 3)))
							(wM (list 'Lsyl 'anr (h 3))))
						(let*
							((NX (bkS_nApp 'bk_idxNext (list src wj wM (h 4) (h 7))))
								(nq (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'La1i (bkM-nat 8)))))
							(let* ((IP (bkS_nApp 'bk_idxPlus (list src wj wM (h 4) nq '(La1i tu1)))))
								(let* ((KE (list 'mEqTrd (list 'opsSym (list 'bkS_nadd1 (list 'mpbird (list 'Lsyl 'bNatCong (h 2)) '(La1i (bkS_TaddNat bkS_sumNat))))) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 2)) (list 'mEqTrd (list 'opsSym IP) (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_idx_4 (list 'mEqTrd (list 'Lsyl 'Taddeq1 (h 5)) (list 'mEqTrd (list 'La1i (bkM-add 8 1)) (list 'opsSym (h 6))))) (list 'Lsyl 'anl NX))))))) (let* ((PH (bkS_nApp 'bk_enterPh (list (h 1) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl wj)) (list 'Lsyl 'anr wj) (list 'Lsyl 'anll (list 'Lsyl 'anr NX)) (list 'Lsyl 'anlr (list 'Lsyl 'anr NX)) (list 'Lsyl 'anrl (list 'Lsyl 'anr NX)) (list 'Lsyl 'anrr (list 'Lsyl 'anr NX)) (h 8))))) (refine (bkE 8 (list 'mpbird (list 'Lsyl 'bkK_phC KE) PH)))))))))))
		(theorem F bkP2_caNlt ((L C class)) #"pNat C -> ~ paLT (bk_ca L C) (bk_ca L mz)"
			(mm1-proof
				(let* ((nA0 '(La1i (ax_mp bkS_sumNat bk_addrNat))))
					(refine
						(list 'mpbird
							(list 'noteqd
								(list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'Lsyl 'Taddeq2 (list 'Dmul02 '(La1i tu8))) (list 'Dadd02 nA0))))
							(list 'sylc 'bkS_fnlt nA0 '(sylc pMulNat (La1i tu8) Lid)))))))
		(theorem F bkP2_l23 ((x y z set)) #"~ ir_l2 x y = ir_l3 x y z"
			(mm1-proof
				(let*
					((P (lambda (a b) (list 'ax_mp b (list 'ax_mp a 'ir_pairIsSet)))) (S 'ir_setIsSet)
						(Z 'ir_czIsSet))
					(let*
						((Inj
								(lambda (a b c d) (list 'Lsyl 'anr (list 'ax_mp d (list 'ax_mp c (list 'ax_mp b (list 'ax_mp a 'ir_pairInjC))))))))
						(let* ((N0 (list 'mt 'ir_eqcom (list 'ax_mp S 'ir_pairNeCz))))
							(let* ((N1 (list 'mt (Inj S Z S (P S Z)) N0)))
								(refine (list 'mt (Inj S (P S Z) S (P S (P S Z))) N1))))))))
		(theorem F bkP2_gs ((e set)) #"~ ir_fGet e = ir_eSet e"
			(list 'mt
				(list 'Lsyl 'anl
					(list 'ax_mp 'ir_setIsSet
						(list 'ax_mp 'ir_catS1
							(list 'ax_mp 'ir_setIsSet (list 'ax_mp 'ir_catS7 'ir_pairInjC)))))
				(sNumNe 7 1)))
		# An argument read from its frame cell is the encoding of its value
		(theorem F bkP2_argE ((L D class) (c0 set) (J M T Y class) (g w s m z x2 set) (bound v set))
			#"bk_here L D c0 J M T g w s m -> bk_arg L J M T z Y -> a64_rd m (bk_xa L (bk_en L J M T) z) x2 -> E. v (ir_look g z v /\ x2 = bk_enc L D Y v)"
			(bkE 3
				(list 'Lmpd (list 'sylc 'bk_hereArg (bkA 3 1) (bkA 3 2))
					(list '!! 'eximd 'v
						(list 'exp
							(list 'iand '(Lsyl anl anr) (list 'sylc 'bk_rdFun (list 'anwl (bkA 3 3)) '(Lsyl anrr anr))))))))
		(theorem F bkP2_q7s ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = Tb1 (Tb1 u1) -> paLT vi (bk_ncell D) -> x_reg r x_rcx = vi -> x_reg r x_rdx = bk_ta L D (bk_tix D vt) -> (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z)) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 17 k))) (V (lambda (x) (list 'Lsyl x 'anl))))
					(let* ((UU (lambda (x) (V (list 'Lsyl x '(Lsyl anl anl))))))
						(let*
							((AR (bkS_nApp 'bkP2_args (list (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) (h 9))))
								(ND (list 'mEqTrd (list 'Lsyl 'anl (h 17)) (list 'bkS_n3Eq (list 'Lsyl 'anrl (h 17)) (list 'Lsyl 'anrr (h 17)) '(La1i mEqId)))))
							(let*
								((SA (bkS_nApp 'bkS_fsetA (list (list 'Lsyl 'anl (h 1)) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) ND))))
								(let* ((XA (bkS_nApp 'bkK_xaLt (list (h 1) (list 'Lsyl 'anrr SA) (list 'Lsyl 'anl AR)))) (AE (bkS_nApp 'bkP2_argE (list (list 'Lsyl (h 10) '(Lsyl anl anl)) (list 'Lsyl (list 'Lsyl 'anrr SA) '(Lsyl anl anl)) 'anlr))) (MOV (V 'anr))) (let* ((RCX (list 'mEqTrd (bkS_nApp 'bkK_movO (list '(La1i tu1) MOV (list 'La1i (bkM-ne 1 0)))) (UU (h 15)))) (RDX (list 'mEqTrd (bkS_nApp 'bkK_movO (list '(La1i tu2) MOV (list 'La1i (bkM-ne 2 0)))) (UU (h 16)))) (RAX (list 'mEqTrd (list 'Lsyl 'anl MOV) '(Lsyl anr anr)))) (let* ((SETP (list 'Lsyl '(!! iex z) (list 'Lsyl '(!! iex v) (list 'iand (list 'iand (UU (list 'Lsyl 'anrr (h 17))) '(Lsyl anl anr)) RAX))))) (let* ((PH (bkP2-MK 17 UU (list 'Lsyl 'orr (list 'iand (UU (h 14)) (list 'Lsyl 'orr (list 'iand (list 'iand RCX RDX) (list 'Lsyl 'orr (list 'iand '(La1i mEqId) (list 'Lsyl 'orr SETP)))))))))) (with-dummies (aux1 aux2 aux3) (bkE 17 (bkS_nApp 'bkK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkS_nApp 'bkP2_insS (list (list 'Lsyl 'anl (h 17)) (list 'Lsyl 'anrl (h 17)) (list 'Lsyl 'anrr (h 17)) (bkP2-or '(orl orr) (list 'iand (h 13) '(La1i mEqId))))) (h 4) (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (list 'Lmpd AE (sElim '(v) (bkP2-NX 17 UU 7 PH)))))))))))))))))))))
		(theorem F bkP2_q8g
			((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi u set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = u8 -> paLT vi (bk_ncell D) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y)) -> E. u (table_cell w vt vi u /\ x_reg r x_rax = bk_enc L D e u) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (list 'Lsyl (bkA 15 n) 'anl))) (V (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((src (list 'Lsyl 'anl (h 1))) (wj (list 'Lsyl 'anl (h 7)))
							(wM (list 'Lsyl 'anr (h 7))) (wT (list 'Lsyl 'anl (h 8)))
							(nd (list 'Lsyl 'anl (h 15))) (fe (list 'Lsyl 'anrl (h 15)))
							(ae (list 'Lsyl 'anrr (h 15))) (ENN '(La1i bkS_enNat)))
						(let*
							((GA (bkS_nApp 'bkP2_getA (list src wj wM wT nd fe ae)))
								(ND (list 'mEqTrd nd (list 'bkS_n3Eq fe ae '(La1i mEqId)))))
							(let*
								((CL (bkS_nApp 'bkK_caLt (list (h 1) ENN (bkS_nApp 'wrW_ltAddR (list ENN '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) (list 'Lsyl 'anl GA)))))))
								(let* ((WR (list 'mpbid (list 'bkM_wrXD '(Lsyl anr (Lsyl anr anl))) 'anr))) (let* ((ADV (bkS_nApp 'bk_advGet (list (V (h 1)) (V wj) (V wM) (V wT) (V (h 10)) (V ND) (V (h 11)) (V (h 12)) (V (h 14)) '(Lsyl anl (Lsyl anr anl)) WR)))) (let* ((FIN (bkS_nApp 'bkP2_fin (list (V (V (h 1))) (V (V (h 6))) (V (V (h 7))) (V (V wT)) (V (V (h 13))) (V (V (list 'Lsyl 'bkP2_size (h 9)))) (V (V (list 'Lsyl 'orl (list 'Lsyl 'bkS_isOpI nd)))) 'anr)))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (bkE 15 (list 'Lsyl '(!! bkK_al2ex u) (list '!! 'iald 'u (list 'exp (bkS_nApp 'bkK_st (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkS_nApp 'bkP2_insG (list nd fe ae (list 'Lsyl 'orr (list 'iand (h 13) '(La1i mEqId))))) (h 4) (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))) (list 'Lsyl 'anl CL) (list 'Lsyl 'anr CL) (list 'Lsyl 'bkP2_caNlt ENN) (list '!! 'iald 'm2 (list 'exp (list 'Lmpd ADV (sElim '(g2 s2) FIN))))))))))))))))))))
		(theorem F bkP2_q8s
			((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi u set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = u8 -> paLT vi (bk_ncell D) -> x_reg r x_rcx = vi -> x_reg r x_rdx = bk_ta L D (bk_tix D vt) -> (bk_node L j M T = ir_eff f a k1 /\ f = ir_eSet e) -> E. z E. u ((a = ir_l3 x y z /\ ir_look g z u) /\ x_reg r x_rax = bk_enc L D e u) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (list 'Lsyl (bkA 16 n) 'anl))) (Y (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((W Y) (X Y) (src (list 'Lsyl 'anl (h 1))) (wj (list 'Lsyl 'anl (h 7)))
							(wM (list 'Lsyl 'anr (h 7))) (wT (list 'Lsyl 'anl (h 8))) (AE '(Lsyl anll anr))
							(LZ '(Lsyl anlr anr)) (RX '(Lsyl anr anr)) (nd (list 'Lsyl 'anl (h 16)))
							(fe (list 'Lsyl 'anr (h 16))))
						(let* ((ND (list 'mEqTrd nd (list 'bkS_n3Eq fe AE '(La1i mEqId)))))
							(let* ((SA (bkS_nApp 'bkS_fsetA (list src wj wM wT ND))))
								(let* ((HND (bkS_nApp 'bkS_fgetH (list (h 9) (list 'Lsyl 'anl SA) (h 10)))) (NVI (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (bkS_nApp 'bkS_fwordArg (list (h 9) (list 'Lsyl 'anrl SA) (h 11))))))) (let* ((TIX (bkS_nApp 'bkS_ftix (list (Y src) '(Lsyl anl anr) '(Lsyl anrl anr)))) (nr9 '(Lsyl indNatCv (Lsyl anl (Lsyl anl anr))))) (let* ((nC (list 'sylc 'pAddNat '(La1i tu40) (list 'sylc 'pAddNat (list 'sylc 'pMulNat nr9 '(La1i pTheNat)) (Y NVI)))) (IDX (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'sylc 'pAddEq (Y (h 15)) (list 'Lsyl 'Tmuleq2 (Y (h 14))))) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Lsyl 'Taddeq1 (list 'Lsyl 'bkLc_k_bk_ta_2 TIX))) (bkS_nApp 'bkP2_cellAddr (list (Y (h 1)) '(Lsyl anl anr) (Y NVI) (Y (h 13)))))))) (let* ((IDX2 (list 'mEqTrd IDX (list 'Lsyl 'bkLc_k_bk_ca_1 (list 'Lsyl 'Taddeq2 (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq1 (list 'opsSym TIX))))))) (NIDX (list 'mpbird (list 'Lsyl 'bNatCong IDX) (list 'sylc 'bk_caNat (Y src) nC))) (NLT (list 'mpbird (list 'noteqd (list 'Lsyl 'word_ltCongL IDX)) (list 'Lsyl 'bkP2_caNlt nC)))) (tac-bind (tac-bind (tac-bind (mm1-call W IDX2) (lambda (%v27) (tac-bind (mm1-call W (Y RX)) (lambda (%v28) (tac-return (list 'bkM_wrD '(La1i mEqId) %v27 %v28)))))) (lambda (%v29) (tac-return (list 'mpbid %v29 'anr)))) (lambda (WR) (tac-bind (tac-bind (tac-bind (mm1-call W (Y (h 1))) (lambda (%v30) (tac-bind (mm1-call W (Y wj)) (lambda (%v31) (tac-bind (mm1-call W (Y wM)) (lambda (%v32) (tac-bind (mm1-call W (Y wT)) (lambda (%v33) (tac-bind (mm1-call W (Y (h 9))) (lambda (%v34) (tac-bind (mm1-call W (Y ND)) (lambda (%v35) (tac-bind (mm1-call W (Y (h 10))) (lambda (%v36) (tac-bind (mm1-call W (Y (h 11))) (lambda (%v37) (tac-bind (mm1-call W (Y LZ)) (lambda (%v38) (tac-bind (mm1-call W (Y (h 13))) (lambda (%v39) (tac-return (list %v30 %v31 %v32 %v33 %v34 %v35 %v36 %v37 %v38 %v39 WR)))))))))))))))))))))) (lambda (%v40) (tac-return (bkS_nApp 'bk_advSet %v40)))) (lambda (ADV) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call W (Y (h 1))) (lambda (%v41) (mm1-call X %v41))) (lambda (%v48) (tac-bind (tac-bind (mm1-call W (Y (h 6))) (lambda (%v42) (mm1-call X %v42))) (lambda (%v49) (tac-bind (tac-bind (mm1-call W (Y (h 7))) (lambda (%v43) (mm1-call X %v43))) (lambda (%v50) (tac-bind (tac-bind (mm1-call W (Y wT)) (lambda (%v44) (mm1-call X %v44))) (lambda (%v51) (tac-bind (tac-bind (mm1-call W (Y (h 12))) (lambda (%v45) (mm1-call X %v45))) (lambda (%v52) (tac-bind (tac-bind (mm1-call W (Y (list 'Lsyl 'bk_sizeSet nd))) (lambda (%v46) (mm1-call X %v46))) (lambda (%v53) (tac-bind (tac-bind (mm1-call W (Y (list 'Lsyl 'orr (list 'Lsyl 'bkL_isEffI nd)))) (lambda (%v47) (mm1-call X %v47))) (lambda (%v54) (tac-return (list %v48 %v49 %v50 %v51 %v52 %v53 %v54 'anr)))))))))))))))) (lambda (%v55) (tac-return (bkS_nApp 'bkP2_fin %v55)))) (lambda (FIN) (let* ((STX (bkS_nApp 'bkK_stx (list (Y (h 1)) (Y (h 2)) (Y (h 3)) (Y (h 5)) (Y (h 6)) (Y (h 7)) (Y (h 8)) (Y (bkS_nApp 'bkP2_insS (list nd fe AE (list 'Lsyl 'orr (list 'iand (h 12) '(La1i mEqId)))))) (Y (h 4)) NIDX NLT (list '!! 'iald 'm2 (list 'exp (list 'Lmpd ADV (sElim '(w2 s2) FIN)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkE 16 (list 'Lsyl '(!! bkK_al2exx z u) (list '!! 'iald 'z (list '!! 'iald 'u (list 'exp (list 'Lmpd HND (sElim '(r9) STX)))))))))))))))))))))))))
		(theorem F bkP2_sshape ((N F A K E X Y class) (bound z set))
			#"E. z (N = ir_eff F A K /\ (F = ir_eSet E /\ A = ir_l3 X Y z)) -> N = ir_eff F A K /\ F = ir_eSet E"
			'(ax_mp (!! ax_gen z @ iand anl anrl) (!! bkK_al2ex z)))
		# Phases 7 and 8 by the node's shape
		(define bkP2-cat
			(mm1-fix-variadic
				(lambda (bkP2-cat %args)
					(let* ((ls (list-tail %args 0)))
						(if (mm1-null? ls) '()
							(if (mm1-null? (car ls)) (mm1-apply-variadic bkP2-cat (cdr ls))
								(cons (car (car ls)) (mm1-apply-variadic bkP2-cat (cons (cdr (car ls)) (cdr ls))))))))))
		(theorem F bkP2_q7 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = Tb1 (Tb1 u1) -> paLT vi (bk_ncell D) -> x_reg r x_rcx = vi -> x_reg r x_rdx = bk_ta L D (bk_tix D vt) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (list 'Lsyl (bkA 15 n) 'anl))))
					(let*
						((args
								(lambda (s9) (bkP2-cat (map h '(1 2 3 4 5 6 7 8)) (list s9) (map h '(9 10 11 12 13 14 15)) '(anr)))))
						(with-dummies (aux1)
							(bkE 15
								(list 'eord (list 'exp (bkS_nApp 'bkP2_q7g (args '(Lsyl orl anr)))) (list 'Lsyl '(!! bkK_al2ex z) (list '!! 'iald 'z (list 'exp (bkS_nApp 'bkP2_q7s (args '(Lsyl orr (Lsyl (!! iex z) anr))))))))))))))
		(theorem F bkP2_q8
			((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 e x y z g w s vt vi u set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_here L D c0 j M T g w s m -> ir_look g x vt -> ir_look g y vi -> q = u8 -> paLT vi (bk_ncell D) -> x_reg r x_rcx = vi -> x_reg r x_rdx = bk_ta L D (bk_tix D vt) -> (bk_node L j M T = ir_op f a k1 /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L j M T = ir_eff f a k1 /\ (f = ir_eSet e /\ a = ir_l3 x y z))) -> (f = ir_fGet e /\ E. u (table_cell w vt vi u /\ x_reg r x_rax = bk_enc L D e u) \/ E. z E. u ((a = ir_l3 x y z /\ ir_look g z u) /\ x_reg r x_rax = bk_enc L D e u)) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (list 'Lsyl (bkA 15 n) '(Lsyl anl anl)))) (SH '(Lsyl anr anl)))
					(let*
						((GG
								(bkS_nApp 'bkP2_q8g (bkP2-cat (map h '(1 2 3 4 5 6 7 8)) (list (list 'Lsyl 'orl SH)) (map h '(9 10 11 12 13)) (list SH '(Lsyl anr anr)))))
							(GS
								(list 'Lsyl '(!! bkK_al2exx z u) (list '!! 'iald 'z (list '!! 'iald 'u (list 'exp (list 'sylc 'absurd '(La1i bkP2_l23) (list 'mEqTrd (list 'opsSym (list 'Lsyl 'anrr SH)) '(Lsyl anll anr))))))))
							(SG
								(list 'exp (list 'sylc 'absurd '(La1i bkP2_gs) (list 'mEqTrd '(opsSym (Lsyl anl anr)) (list 'Lsyl 'anr SH)))))
							(SS
								(list 'exp (bkS_nApp 'bkP2_q8s (bkP2-cat (map (lambda (n) (list 'Lsyl (h n) 'anl)) '(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15)) (list SH 'anr))))))
						(with-dummies (aux1)
							(bkE 15
								(list 'eord (list 'exp (list 'eord (list 'exp GG) GS)) (list 'exp (list 'Lmpd '(Lsyl bkP2_sshape anr) (list 'exp (list 'eord SG SS)))))))))))
		(define (bkP2-ex vs body)
			(if (mm1-null? vs) (list 'exp body)
				(list 'Lsyl (list '!! 'bkK_al2ex (car vs)) (list '!! 'iald (car vs) (bkP2-ex (cdr vs) body)))))
		# Steps of table `get` and `set`
		(theorem F pub bk_stepMem ((L D class) (c0 w tr p r m t k j M T q set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_phMem L D c0 j M T q r m -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((base (map (lambda (n) (list 'Lsyl (bkA 9 n) 'anl)) '(1 3 4 5 6 7 8 9)))
						(S '(Lsyl anll anr)) (HE '(Lsyl anlr anr)) (LX '(Lsyl anll (Lsyl anr anr)))
						(LY '(Lsyl anlr (Lsyl anr anr))))
					(let* ((up (lambda (d xs) (map (lambda (x) (list 'Lsyl x d)) xs))))
						(let* ((A1 (lambda (d) (up d (bkP2-cat base (list S HE LX LY))))))
							(let* ((Q (lambda (n d . xs) (list 'exp (bkS_nApp n (bkP2-cat (A1 d) xs))))))
								(let* ((C0 (Q 'bkP2_q0 'anl 'anr)) (C1 (Q 'bkP2_q1 'anl '(Lsyl anl anr) '(Lsyl anr anr))) (C2 (Q 'bkP2_q2 'anl '(Lsyl anl anr) '(Lsyl anr anr))) (C3 (Q 'bkP2_q3 'anl 'anr)) (C4 (list 'exp (bkS_nApp 'bkP2_q4 (bkP2-cat (up 'anl base) (up 'anl (list S)) '((Lsyl anl anr) (Lsyl anr anr)))))) (D2 '(Lsyl anl anl)) (D3 '(Lsyl anl (Lsyl anl anl)))) (let* ((VI2 '(Lsyl anl (Lsyl anr anl))) (VI3 '(Lsyl anl (Lsyl anr (Lsyl anl anl)))) (RCX '(Lsyl anll (Lsyl anr anl))) (RDX '(Lsyl anlr (Lsyl anr anl)))) (let* ((C5 (Q 'bkP2_q5 D2 'anr VI2)) (C6 (Q 'bkP2_q6 D2 '(Lsyl anl anr) VI2 '(Lsyl anr anr))) (B3 (lambda xs (bkP2-cat (up D3 base) (up D3 (list HE LX LY)) xs)))) (let* ((C7 (list 'exp (bkS_nApp 'bkP2_q7 (B3 'anr VI3 RCX RDX (list 'Lsyl S D3))))) (C8 (list 'exp (bkS_nApp 'bkP2_q8 (B3 '(Lsyl anl anr) VI3 RCX RDX (list 'Lsyl S D3) '(Lsyl anr anr)))))) (let* ((C58 (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'eord C5 C6) (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord C7 C8)))))))) (with-dummies (aux1 aux2 aux3 aux4) (bkE 9 (bkP2-ex '(f a k1 e x y g w9 s vt vi) (list 'Lmpd '(Lsyl anr (Lsyl anr anr)) (list 'eord (list 'eord (list 'eord (list 'eord (list 'eord C0 C1) C2) C3) C4) C58))))))))))))))))))
