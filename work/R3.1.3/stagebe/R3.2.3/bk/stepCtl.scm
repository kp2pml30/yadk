# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/stepCtl.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk stepCtl)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk stepJA) F) R3.1.3/stagebe/R3.2.3/bk/stepJA:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk flow) F) R3.1.3/stagebe/R3.2.3/bk/flow:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk exec) F) R3.1.3/stagebe/R3.2.3/bk/exec:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk stepOp) F) R3.1.3/stagebe/R3.2.3/bk/stepOp:)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 a64 sem) bkM-add bkM-lt bkM-nat bkM-ne)
		(only (R3.1.3 stagebe R3.2.3 bk bkLcong) bkLc-cong)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk stepK) bkLc-tab) stepK:)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sElim sExps sH sUp)
		(only (R3.1.3 stagebe R3.2.3 bk flow) sNumNe)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE bkS_nApp)
		(only (R3.1.3 stagebe R3.2.3 bk stepMem) bkP2-cat bkP2-ex bkP2-or)
		(only (R3.1.3 stagebe R3.2.3 bk stepOp) bkP3-next bkP3-phI bkP3-plus)
		(only (R3.1.3 stagebe R3.2.3 bk table) bkL-tu))
	(export F bkP4-XE bkP4-LT bkP4-NX bkP4-NX%m bkP4-MX bkP4-MX%m bkP4-IX bkP4-BK bkP4-BL bkP4-BN bkP4-BN%m bkP4-BM bkP4-BM%m bkP4-BI bkP4-AR bkP4-wrap bkP4-z0 bkP4-J6 bkP4-Jx bkP4-iexs bkP4-jI bkP4-jXE bkP4-JQ bkP4-JFS bkP4-JN bkP4-JN%m bkP4-JM bkP4-JM%m bkP4-JI bkP4-nN)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/stepCtl"))
		# the lemma table of stepK
		(define bkLc-tab stepK:bkLc-tab)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/stepJA:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/flow:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/exec:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/stepOp:F)
		# `exit`, jump, branch, entry, padding and address 0 slots, helper prefix `bkP4_`
		(theorem F bkP4_insP ((M R N S M2 Xc Yc class))
			#"Xc = Yc -> (a64_ins M Xc R N S M2 <-> a64_ins M Yc R N S M2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45)
					(bkLc-cong bkLc-tab 'a64_ins 1))))
		(theorem F bkP4_emitP ((M R N S B Z D Xc Yc class) (e set))
			#"Xc = Yc -> (x_emitStep M Xc R N S B Z D e <-> x_emitStep M Yc R N S B Z D e)"
			(mm1-proof (bkLc-cong bkLc-tab 'x_emitStep 1)))
		# `exit`: the argument is a bit in its frame cell, the phase intro, the source `exit` follows its status
		(theorem F bkP4_xEnd ((L D class) (J M T x0 set))
			#"bk_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_exit x0 -> bk_arg L J M T x0 (ir_tWord ir_w1) /\ ~ paLT bk_fs (bk_en L J M T)"
			(mm1-proof
				(let* ((h (lambda (k) (sH 5 k))))
					(let*
						((isEnd
								(lambda (d) (list 'orrd (list '!! 'put 'x9 (list 'exp (list 'mEqTrd (list 'Lsyl (sUp d (h 5)) 'anr) '(sylc ir_pairEq (La1i mEqId) (opsSym (Lsyl (bi2i mSetEq) anl)))))))))
							(N2 (list 'sylc 'ir_eqtr3 (sUp 1 (h 5)) '(Lsyl anl anr))))
						(let*
							((MID (list 'exp (list 'sylc 'bkL_endNot (isEnd 1) '(Lsyl orl (Lsyl anr anr)))))
								(BR (list 'syl5 'anr (sElim '(x7 b7 c7) (list 'sylc 'bkL_endNot (isEnd 1) '(Lsyl orr (Lsyl bkL_isBrI (Lsyl anl anr)))))))
								(EX (sElim '(x7) (list 'iand (list 'mpbid (list 'Lsyl 'bkS_fargCong (list 'opsSym (list 'Lsyl 'anr (list 'Lsyl '(ax_mp ir_setIsSet (ax_mp ir_catS4 (ax_mp ir_setIsSet (ax_mp ir_catS4 ir_pairInjC)))) N2)))) '(Lsyl anl (Lsyl anr anr))) '(Lsyl anr (Lsyl anr anr)))))
								(JM (sElim '(x7 a7) (list 'sylc 'absurd (list 'La1i (sNumNe 4 3)) (list 'Lsyl 'anl (list 'Lsyl '(ax_mp ir_catPS (ax_mp ir_catS3 (ax_mp ir_setIsSet (ax_mp ir_catS4 ir_pairInjC)))) N2))))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
								(sExps 5 (list 'Lmpd (sApp 'bk_kind (h 1) (h 2) (h 3) (h 4)) (list 'eord (list 'eord MID BR) (list 'syl5 'anl (list 'eord EX JM)))))))))))
		(theorem F bkP4_encW1 ((L D X class)) #"bk_enc L D (ir_tWord ir_w1) X = X"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (sem-unfold 'ir_tWord '((cz)))
								(lambda (%v1) (tac-bind (sem-unfold 'ir_tCode '((cv s))) (lambda (%v2) (bkL-tu %v1 %v2 'Lid)))))
							(lambda (%v3) (tac-return (cdr %v3)))) (lambda (%v4) (tac-return (car %v4))))
					(lambda (c1)
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (sem-unfold 'ir_tWord '((cz))) (lambda (%v5) (tac-bind (sem-unfold 'ir_tTable '((cv w) (cv e))) (lambda (%v6) (bkL-tu %v5 %v6 'Lid))))) (lambda (%v7) (tac-return (cdr %v7))))
								(lambda (%v8) (tac-return (car %v8))))
							(lambda (c2)
								(refine (list 'Teqtr (list 'ax_mp (list 'ax_mp 'tru (list '!! 'nexd 's (list 'La1i (list 'ax_mp c1 'inot)))) 'wr_iteF) (list 'ax_mp (list 'ax_mp 'tru (list '!! 'nexd 'w (list '!! 'nexd 'e (list 'La1i (list 'ax_mp c2 'inot))))) 'wr_iteF)))))))))
		(theorem F bkP4_argW1 ((L D class) (c0 set) (J M T class) (g w s m y v x set))
			#"bk_here L D c0 J M T g w s m -> bk_arg L J M T y (ir_tWord ir_w1) -> ir_look g y v -> a64_rd m (bk_xa L (bk_en L J M T) y) x -> x = v"
			(bkE 4
				(list 'Lmpd (list 'sylc 'bk_hereArg (bkA 4 1) (bkA 4 2))
					(list '!! 'opsElim 'v2
						(list 'exp
							(list 'mEqTrd (list 'sylc 'bk_rdFun (list 'anwl (bkA 4 4)) '(Lsyl anrr anr)) (list 'mEqTrd '(La1i bkP4_encW1) (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'ir_lookFun '(Lsyl anl anr) (list 'anwl (bkA 4 3)))))))))))
		(theorem F bkP4_k_bk_phExit_3 ((L D M T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phExit L D c0 Xc M T Q r m <-> bk_phExit L D c0 Yc M T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'bk_phExit 3))))
		(theorem F bkP4_k_bk_phExit_4 ((L D J T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phExit L D c0 J Xc T Q r m <-> bk_phExit L D c0 J Yc T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'bk_phExit 4))))
		(theorem F bkP4_k_bk_phExit_5 ((L D J M Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phExit L D c0 J M Xc Q r m <-> bk_phExit L D c0 J M Yc Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'bk_phExit 5))))
		(theorem F bkP4_k_bk_phExit_6 ((L D J M T class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phExit L D c0 J M T Xc r m <-> bk_phExit L D c0 J M T Yc r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkLc-cong bkLc-tab 'bk_phExit 6))))
		(theorem F bkP4_phExitI ((L D class) (c0 r m j M T q set) (K class))
			#"K = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_phExit L D c0 j M T q r m -> bk_ph L D c0 K r m"
			(mm1-proof
				(bkP3-phI 'bkP4_k_bk_phExit_3 'bkP4_k_bk_phExit_4 'bkP4_k_bk_phExit_5 'bkP4_k_bk_phExit_6
					(lambda (p) (list 'Lsyl 'orr (list 'Lsyl 'orr (list 'Lsyl 'orl p)))))))
		(theorem F bkP4_nextX ((L D class) (c0 r m k j M T q set) (C C1 class))
			#"bk_src L D -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (bk_size L j M T) -> bk_phExit L D c0 j M T C1 r m -> bk_ph L D c0 (ms k) r m"
			(mm1-proof (bkP3-next 'bkP4_phExitI 'bkP4_k_bk_phExit_6)))
		(theorem F bkP4_mkX ((L D class) (c0 set) (J M T Q class) (r m set) (bound x g w s c set))
			#"bk_node L J M T = ir_exit x -> bk_here L D c0 J M T g w s m -> ir_look g x c -> (Q = mz \/ (Q = u1 /\ x_reg r x_rdi = c) \/ (Q = u2 /\ (x_reg r x_rdi = c /\ x_reg r x_rax = x_exitNr))) -> bk_phExit L D c0 J M T Q r m"
			(bkE 4
				(list 'Lsyl '(!! iex x)
					(list 'Lsyl '(!! iex g)
						(list 'Lsyl '(!! iex w)
							(list 'Lsyl '(!! iex s) (list 'Lsyl '(!! iex c) (list 'iand (list 'iand (bkA 4 1) (bkA 4 2)) (list 'iand (bkA 4 3) (bkA 4 4))))))))))
		(theorem F bkP4_insX ((L D J M T Q class) (bound x set) (E (class x)))
			#"bk_node L J M T = ir_exit x -> (Q = mz /\ E = bk_eLd x_rdi (bk_xa L (bk_en L J M T) x)) \/ (Q = u1 /\ E = bk_eMovI x_rax x_exitNr) \/ (Q = u2 /\ E = bk_eSys) -> bk_ins L D J M T Q E"
			(mm1-proof
				(let* ((X8 '(Lsyl (bi2i mSetEq) anl)))
					(let*
						((CONG
								(list 'oreqd (list 'oreqd (list 'aneq2d (list 'Lsyl 'Teqeq2 (list 'Lsyl 'bkLc_k_bk_eLd_1 (list 'Lsyl 'bkLc_k_bk_xa_2 X8)))) 'biidd) 'biidd)))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
							(bkE 2
								(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orr (list '!! 'put 'x8 (list 'exp (list 'iand (list 'mEqTrd '(Lsyl anl anr) (list 'opsSym (list 'sylc 'ir_pairEq '(La1i mEqId) X8))) (list 'mpbird CONG '(Lsyl anr anr))))))))))))))
		# `bk_next` at a configuration that may `exit`
		(theorem F bkP4_nextE ((L D class) (c0 tr p r m t set) (bound t3 p2 r2 m2 b z d e p3 r3 m3 u bit set))
			#"a64_cfg p r m tr t -> ~ E. p2 E. r2 E. b E. z E. d E. e x_emitStep m p r p2 r2 b z d e -> A. p2 A. r2 A. m2 (a64_ins m p r p2 r2 m2 -> A. t3 (a64_cfg p2 r2 m2 tr t3 -> bk_inv L D c0 tr t3)) -> A. p3 A. r3 A. m3 A. u A. bit (a64_cfg p3 r3 m3 u t -> x_exitStep m3 p3 r3 bit -> bk_exits L c0 bit) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((cf (bkA 4 1)) (ne (bkA 4 2)) (ok (bkA 4 3)))
					(refine
						(bkE 4
							`(iand
								(!! iald t2 (exp (Lmpd (sylc bk_stepCases (anwl ,cf) anr) (eord (exp (Lmpd anr (Lsyl (Lsyl (!! bkK_al2ex p2) (alimi (Lsyl (!! bkK_al2ex r2) (alimi (Lsyl (!! bkK_al2ex m2) (alimi bkK_okU)))))) (anwll ,ok)))) (exp (sylc absurd (anwll ,ne) anr))))))
								,(bkA 4 4)))))))
		# The phases of `exit`. Hypotheses: 1 ok, 2 configuration, 3 state, 4 memory, 5 rip, 6 slot index, 7-8 position,
		# 9 node, 10 here, 11 the bit, then the phase
		(define (bkP4-XE n)
			(bkS_nApp 'bkP4_xEnd
				(list (list 'Lsyl 'anl (bkA n 1)) (list 'Lsyl 'anl (bkA n 7)) (list 'Lsyl 'anr (bkA n 7))
					(list 'Lsyl 'anl (bkA n 8)) (bkA n 9))))
		(define (bkP4-LT n c)
			(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bk_sizeExit (bkA n 9)))
				(list 'La1i (bkM-lt c 3))))
		(define (bkP4-NX n U c ph)
			(bkS_nApp 'bkP4_nextX
				(list (U (list 'Lsyl 'anl (bkA n 1))) (U (bkA n 6)) (U (bkA n 7))
					(U (list 'Lsyl 'anl (bkA n 8))) (U (bkA n 12)) (list 'La1i (bkM-nat c))
					(list 'La1i (bkM-add c 1)) (U (bkP4-LT n (+ c 1))) ph)))
		(define (bkP4-NX%m n U c ph)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 1)))
						(lambda (%v9)
							(tac-bind (mm1-call U (bkA n 6))
								(lambda (%v10) (tac-bind (mm1-call U (bkA n 7)) (lambda (%v11) (tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 8))) (lambda (%v12) (tac-bind (mm1-call U (bkA n 12)) (lambda (%v13) (tac-bind (mm1-call U (bkP4-LT n (+ c 1))) (lambda (%v14) (tac-return (list %v9 %v10 %v11 %v12 %v13 (list 'La1i (bkM-nat c)) (list 'La1i (bkM-add c 1)) %v14 ph))))))))))))))
					(lambda (%v15) (tac-return (bkS_nApp 'bkP4_nextX %v15))))))
		(define (bkP4-MX n U ph) (bkS_nApp 'bkP4_mkX (list (U (bkA n 9)) (U (bkA n 10)) (U (bkA n 11)) ph)))
		(define (bkP4-MX%m n U ph)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (bkA n 9))
						(lambda (%v16)
							(tac-bind (mm1-call U (bkA n 10))
								(lambda (%v17) (tac-bind (mm1-call U (bkA n 11)) (lambda (%v18) (tac-return (list %v16 %v17 %v18 ph))))))))
					(lambda (%v19) (tac-return (bkS_nApp 'bkP4_mkX %v19))))))
		(define (bkP4-IX n path)
			(bkS_nApp 'bkP4_insX (list (bkA n 9) (bkP2-or path (list 'iand (bkA n 12) '(La1i mEqId))))))
		(theorem F bkP4_x0 ((L D class) (c0 tr p r m t k j M T q set) (bound x g w s c set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_exit x -> bk_here L D c0 j M T g w s m -> ir_look g x c -> q = mz -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkA 12 i))) (U (lambda (x) (list 'Lsyl x '(Lsyl anl anl))))
						(XE (bkP4-XE 12)))
					(let*
						((XA (bkS_nApp 'bkK_xaLt (list (h 1) (list 'Lsyl 'anl XE) (list 'Lsyl 'anr XE))))
							(XV
								(bkS_nApp 'bkP4_argW1 (list (U (h 10)) (U (list 'Lsyl 'anl XE)) (U (h 11)) 'anlr))))
						(let*
							((PH (bkP4-MX 12 U (bkP2-or '(orl orr) (list 'iand '(La1i mEqId) (list 'mEqTrd '(Lsyl anl anr) XV))))))
							(with-dummies (aux1)
								(bkE 12 (bkS_nApp 'bkK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-IX 12 '(orl orl)) (h 4) (list 'La1i (list 'iani (bkM-nat 7) (bkM-lt 7 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (bkP4-NX 12 U 0 PH))))))))))))))
		(theorem F bkP4_x1 ((L D class) (c0 tr p r m t k j M T q set) (bound x g w s c set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_exit x -> bk_here L D c0 j M T g w s m -> ir_look g x c -> q = u1 -> x_reg r x_rdi = c -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 13 i))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((RDI
								(list 'mEqTrd (bkS_nApp 'bkK_movO (list (list 'La1i (bkM-nat 7)) 'anr (list 'La1i (bkM-ne 7 0)))) (U (h 13)))))
						(let*
							((PH (bkP4-MX 13 U (bkP2-or '(orr) (list 'iand '(La1i mEqId) (list 'iand RDI '(Lsyl anl anr)))))))
							(with-dummies (aux1)
								(bkE 13 (bkS_nApp 'bkK_movI (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-IX 13 '(orl orr)) (h 4) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 16)) (list 'La1i (list 'iani (bkM-nat 60) (bkM-lt 60 18446744073709551616))) (list '!! 'iald 'r2 (list 'exp (bkP4-NX 13 U 1 PH))))))))))))
		(theorem F bkP4_x2 ((L D class) (c0 tr p r m t k j M T q set) (bound x g w s c set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_exit x -> bk_here L D c0 j M T g w s m -> ir_look g x c -> q = u2 -> x_reg r x_rdi = c -> x_reg r x_rax = x_exitNr -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 14 i))) (H (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 7)) (R6 (h 8)) (INS (bkP4-IX 14 '(orr))))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 6)) (list 'Lsyl 'anl IL))) (lk (list 'mpbird (list 'Lsyl 'word_ltCongL (h 6)) (list 'Lsyl 'anr IL))) (KE (list 'mEqTrd (list 'Lsyl 'x_atCong (h 6)) (bkS_nApp 'bk_EAt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6) INS)))))
								(let* ((SLOT (list 'mpbid (list 'bitrd (list 'Lsyl 'bkK_k_bk_slot_1 (list 'opsSym (h 5))) (list 'Lsyl 'bkK_k_bk_slot_2 KE)) (list 'Lsyl 'anl (bkS_nApp 'bk_slotAt (list (h 1) (h 4) nk lk))))) (np (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'bk_addrNat nk)))) (let* ((SYS (lambda (N S M2 ds) (sApp (cons '! (cons 'bk_exSys (bkP2-cat (list 'm 'p 'r N S M2) ds))) SLOT np (h 14))))) (let* ((CI (list 'sylc 'bk_cfgInj (H (h 2)) '(Lsyl anr anl)))) (let* ((EXR (list 'mpbird (bkS_nApp 'bkK_exitC (list (list 'Lsyl 'anrl (list 'Lsyl 'anr CI)) (list 'Lsyl 'anl CI) (list 'Lsyl 'anl (list 'Lsyl 'anr CI)))) 'anr)) (RFL '(Lsyl (bi1i mSetEq) (La1i mEqId)))) (let* ((CB (list 'Lsyl '(bi1i mSetEq) (list 'mEqTrd (list 'opsSym (H (h 13))) (list 'Lsyl 'anrl EXR))))) (let* ((LOOK (list 'mpbid (list 'bkS_Tsyl3 'ir_lookCong RFL RFL CB) (H (h 11))))) (with-dummies (aux1) (bkE 14 (bkS_nApp 'bkP4_nextE (list (h 2) (list 'Lsyl 'anr (SYS 'm 'm 'm '(p2 r2 b z d e))) (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list 'sylc 'absurd (list 'Lsyl (list 'Lsyl 'anl (SYS 'p2 'r2 'm2 '(n9 s9 b9 z9 d9 e9))) 'anl) 'anr))))) (list '!! 'iald 'p3 (list '!! 'iald 'r3 (list '!! 'iald 'm3 (list '!! 'iald 'u (list '!! 'iald 'bit (list 'exp (list 'exp (bkS_nApp 'bk_exitSrc (list (H (h 1)) (H (list 'Lsyl 'anl (h 7))) (H (h 9)) (H (list 'Lsyl 'anl (h 10))) LOOK)))))))))))))))))))))))))
		# Steps of `exit`
		(theorem F pub bk_stepExit ((L D class) (c0 w tr p r m t k j M T q set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_phExit L D c0 j M T q r m -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((base (map (lambda (n) (list 'Lsyl (bkA 9 n) 'anl)) '(1 3 4 5 6 7 8 9))))
					(let*
						((A1
								(lambda (d . xs) (bkP2-cat (map (lambda (x) (list 'Lsyl x d)) (bkP2-cat base '((Lsyl anll anr) (Lsyl anlr anr) (Lsyl anrl anr)))) xs))))
						(refine
							(bkE 9
								(bkP2-ex '(x g w9 s c) (list 'Lmpd '(Lsyl anrr anr) (list 'eord (list 'eord (list 'exp (bkS_nApp 'bkP4_x0 (A1 'anl 'anr))) (list 'exp (bkS_nApp 'bkP4_x1 (A1 'anl '(Lsyl anl anr) '(Lsyl anr anr))))) (list 'exp (bkS_nApp 'bkP4_x2 (A1 'anl '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anrr anr)))))))))))))
		# Slots in a phase are below the total; their addresses are words
		(theorem F bkP4_phLt ((L D class) (c0 r m set) (K class))
			#"bk_src L D -> bk_ph L D c0 K r m -> pNat K /\ paLT K (bk_total L)"
			(mm1-proof
				(let* ((R '(Lsyl anlr anr)) (KE '(Lsyl anll anr)))
					(let*
						((IL
								(bkS_nApp 'bk_idxLt (list 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl R)) (list 'Lsyl 'anr (list 'Lsyl 'anl R)) (list 'Lsyl 'anl (list 'Lsyl 'anr R)) (list 'Lsyl 'anr (list 'Lsyl 'anr R))))))
						(refine
							(bkP2-ex '(j M T q)
								(list 'iand (list 'mpbird (list 'Lsyl 'bNatCong KE) (list 'Lsyl 'anl IL)) (list 'mpbird (list 'Lsyl 'word_ltCongL KE) (list 'Lsyl 'anr IL)))))))))
		(theorem F bkP4_addrW ((L D K class))
			#"bk_ok L D -> pNat K -> paLT K (bk_total L) -> x_word (bk_addr K)"
			(mm1-proof
				(let*
					((RL
							(bkS_nApp 'bkK_ripLt
								(list (bkA 3 1) (bkA 3 2) (bkA 3 3) '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10))))))
					(refine
						(bkE 3
							(list 'mpbird
								(list 'Lsyl 'bkK_wordC (list 'opsSym (list 'Dadd02 (list 'Lsyl 'bk_addrNat (bkA 3 2)))))
								(list 'sylc 'bkK_31w (list 'Lsyl 'anl RL) (list 'Lsyl 'anr RL))))))))
		# `JMP RCX` to the start of a slot in a phase
		(theorem F bkP4_jmp ((L D class) (c0 tr p r m t k j M T q set) (K class))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_ins L D j M T q bk_eJmp -> bk_mem L D m -> x_reg r x_rcx = bk_addr K -> bk_ph L D c0 K r m -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (n) (bkA 11 n))))
					(let* ((src (list 'Lsyl 'anl (h 1))) (R5 (h 6)) (R6 (h 7)))
						(let*
							((IL (bkS_nApp 'bk_idxLt (list src (list 'Lsyl 'anl R5) (list 'Lsyl 'anr R5) (list 'Lsyl 'anl R6) (list 'Lsyl 'anr R6))))
								(PL (bkS_nApp 'bkP4_phLt (list src (h 11)))))
							(let*
								((nk (list 'mpbird (list 'Lsyl 'bNatCong (h 5)) (list 'Lsyl 'anl IL))) (AW (bkS_nApp 'bkP4_addrW (list (h 1) (list 'Lsyl 'anl PL) (list 'Lsyl 'anr PL)))))
								(let* ((np (list 'mpbird (list 'Lsyl 'bNatCong (h 4)) (list 'Lsyl 'bk_addrNat nk)))) (let* ((LF (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))) (slot '(Lsyl anr anl)) (ins 'anr)) (let* ((EX (bkS_nApp 'bk_exJmp (list slot (LF np) ins)))) (let* ((P0 (list 'mEqTrd (list 'Lsyl 'anr EX) (LF (h 10)))) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))) (let* ((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stSame (list (list 'Lsyl 'anll (LF (h 3))) (list 'mpbird (list 'Lsyl 'bkK_wordC P0) (LF AW)) (list 'Lsyl 'anr (LF (h 3))) (list 'Lsyl 'anll EX))))) (PH2 (list 'mpbid (list 'Lsyl 'bkK_phM MM) (list 'mpbid (list 'Lsyl 'bkK_phR (list 'opsSym (list 'Lsyl 'anll EX))) (LF (h 11)))))) (let* ((POS (list '!! 'opsUseNat 'k2 (LF (list 'Lsyl 'anl PL)) (bkS_nApp 'bkK_posSlot (list (list 'mEqTrd (list 'anwl P0) (list 'Lsyl 'bkLc_k_bk_addr_0 '(opsSym anrr))) (list 'mpbid (list 'Lsyl 'bkK_phC '(opsSym anrr)) (list 'anwl PH2))))))) (let* ((F% (list 'iand (list 'iand ST (list 'mpbid (list 'Lsyl 'bkK_mM MM) (LF (h 9)))) POS))) (with-dummies (aux1 aux2) (bkE 11 (bkS_nApp 'bkK_step (list (h 1) (h 2) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) '(La1i bk_nsJmp) (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list 'exp F%))))))))))))))))))))))
		# A `w1` value is 0 or 1
		(theorem F bkP4_bit ((c set)) #"word_below word_mod1 c -> c = cz \/ c = c1"
			(mm1-proof
				(let* ((nc '(Lsyl indNatCv anl)))
					(let* ((LT2 (list 'mpbid '(Lsyl ordLtCongR (bkS_nadd1 (La1i tu1))) 'anr)))
						(refine
							(list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc nc '(La1i tu1)) LT2)
								(list 'eord (list 'exp (list 'Lsyl 'orl (list 'sylc 'bkL_lt1 (list 'anwl nc) 'anr))) '(exp (Lsyl orr (mEqTrd anr (La1i (Teqtr (Teqcom wrW_s0) mEqId))))))))))))
		(theorem F bkP4_fvalW1 ((L D class) (v set))
			#"bk_val L D (ir_tWord ir_w1) v -> word_below word_mod1 v"
			(with-dummies (aux1 aux2 aux3)
				(list 'Lmpd 'anl
					(sElim '(y9 x9)
						(list 'mpbid '(Lsyl bkS_sbelowCong (Lsyl (bi1i mSetEq) (Lsyl anlr anr)))
							'(mpbid (Lsyl bkS_valW1 (Lsyl anll anr)) (Lsyl anr anr)))))))
		(theorem F bkP4_bitArg ((L D class) (c0 set) (J M T class) (g w s m x va set))
			#"bk_here L D c0 J M T g w s m -> bk_arg L J M T x (ir_tWord ir_w1) -> ir_look g x va -> va = cz \/ va = c1"
			(sExps 3
				(list 'Lmpd (sApp 'bk_hereArg (sH 3 1) (sH 3 2))
					(sElim '(v9)
						(list 'Lsyl 'bkP4_bit
							(list 'mpbid (list 'Lsyl 'bkS_sbelowCong (list 'Lsyl 'eqcom (list 'sylc 'ir_lookFun (list 'Lsyl (sH 3 3) 'anl) '(Lsyl anl anr)))) '(Lsyl bkP4_fvalW1 (Lsyl anrl anr))))))))
		# A branch: its node is a group head, its argument a bit with its frame cell below `2^31`
		(theorem F bkP4_grpFs ((L D J class) (M set))
			#"bk_blockOk L D J -> word_below (ms (bk_n L J)) M -> bk_isBr (bk_node L J M mz) -> ~ paLT bk_fs (bk_en L J M mz)"
			(with-dummies (aux1 aux2)
				'(exp @ exp @ Lmpd
					(sylc bkL_blkGrp anll (iand (Lsyl anl anlr) (bkS_Tsyl3 bkL_brLt anll anlr anr))) @ eord
					(exp @ sylc absurd (Lsyl bkL_midNotBr anr) (Lsyl anr anl))
					(exp @ Lsyl (!! eex x @ !! eex b @ !! eex c anrl) anr))))
		(theorem F bkP4_brK ((L D class) (J M T x0 b0 d0 set))
			#"bk_src L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_br x0 b0 d0 -> T = mz /\ (bk_arg L J M T x0 (ir_tWord ir_w1) /\ ~ paLT bk_fs (bk_en L J M T))"
			(mm1-proof
				(let*
					((h (lambda (i) (bkA 5 i))) (PS3 '(ax_mp ir_catPS (ax_mp ir_setIsSet ir_pairIsSet)))
						(TZ '(Lsyl anl anr)))
					(let*
						((OUT
								(list 'ax_mp PS3 (list 'ax_mp 'ir_catS2 (list 'ax_mp PS3 '(ax_mp ir_catS2 ir_pairInjC)))))
							(IN
								'(ax_mp ir_catPS (ax_mp ir_setIsSet (ax_mp ir_catPS (ax_mp ir_setIsSet ir_pairInjC)))))
							(N2 (list 'sylc 'ir_eqtr3 (list 'anwl (h 5)) '(Lsyl anl anr))))
						(let*
							((XEQ (list 'Lsyl 'anl (list 'Lsyl IN (list 'Lsyl 'anr (list 'Lsyl OUT N2)))))
								(FS0 (bkS_nApp 'bkP4_grpFs (list (list 'anwl (list 'sylc 'bkL_srcBlk (h 1) (h 2))) (list 'anwl (h 3)) (list 'Lsyl 'bkL_isBrI (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_node_3 (list 'opsSym TZ)) (list 'anwl (h 5))))))))
							(let*
								((BR (list 'exp (list 'iand TZ (list 'iand (list 'Lmpd '(Lsyl anr anr) (list 'anwl (sElim '(x7 b7 c7) (list 'mpbid (list 'Lsyl 'bkS_fargCong (list 'opsSym XEQ)) '(Lsyl anr anr))))) (list 'mpbird (list 'noteqd (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkLc_k_bk_en_3 TZ))) FS0))))))
								(refine (bkE 5 (list 'Lmpd (bkS_nApp 'bk_kind (list (h 1) (h 2) (h 3) (h 4))) (list 'eord (list 'eord (list 'exp (list 'sylc 'absurd '(Lsyl bkL_midNotBr (Lsyl anl anr)) (list 'Lsyl 'bkL_isBrI (list 'anwl (h 5))))) BR) (list 'exp (list 'sylc 'bkL_endNot '(Lsyl anr anr) (list 'Lsyl 'orr (list 'Lsyl 'bkL_isBrI (list 'anwl (h 5))))))))))))))))
		# The phase of the then-arm and of the next spine group after a branch
		(theorem F bkP4_thenPh ((L D class) (c0 j M T g w s m x b d c r set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> T = mz -> bk_here L D c0 j M T g w s m -> bk_node L j M T = ir_br x b d -> ir_look g x c -> c = c1 -> bk_ph L D c0 (bk_idx L j M u1 mz) r m"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 8 i))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((BR0
								(list 'Lsyl 'bkL_isBrI (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_node_3 (list 'opsSym (h 4))) (h 6)))))
						(let* ((IB (bkS_nApp 'bk_idxBr (list (list 'Lsyl 'anl (h 1)) (h 2) (h 3) BR0))))
							(refine
								(bkE 8 (list '!! 'opsUse 's2 (bkS_nApp 'bk_brThen (list (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8))) (bkS_nApp 'bk_enterPh (list (U (h 1)) (U (list 'word_belowNat (h 2))) (U (list 'Lsyl 'anr (h 2))) (U (list 'word_belowNat (h 3))) (U (list 'Lsyl 'anr (h 3))) '(La1i tu1) (U (list 'Lsyl 'anl IB)) 'anr))))))))))
		(theorem F bkP4_elsePh ((L D class) (c0 j M T g w s m x b d c r set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> T = mz -> bk_here L D c0 j M T g w s m -> bk_node L j M T = ir_br x b d -> ir_look g x c -> c = cz -> bk_ph L D c0 (bk_idx L j (ms M) mz mz) r m"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 8 i))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((BR0
								(list 'Lsyl 'bkL_isBrI (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_node_3 (list 'opsSym (h 4))) (h 6)))))
						(let* ((IB (bkS_nApp 'bk_idxBr (list (list 'Lsyl 'anl (h 1)) (h 2) (h 3) BR0))))
							(refine
								(bkE 8 (list '!! 'opsUse 's2 (bkS_nApp 'bk_brElse (list (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8))) (bkS_nApp 'bk_enterPh (list (U (h 1)) (U (list 'word_belowNat (h 2))) (U (list 'Lsyl 'anr (h 2))) (U (list 'Lsyl 'pSuccNat (list 'word_belowNat (h 3)))) (U (list 'Lsyl 'anl (list 'Lsyl 'anr IB))) '(La1i pZeroNat) (U (list 'Lsyl 'anr (list 'Lsyl 'anr IB))) 'anr))))))))))
		# Branch phases: intro, next slot, slot `N` later, the phase and slot from their parts
		(theorem F bkP4_k_bk_phBr_3 ((L D M T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phBr L D c0 Xc M T Q r m <-> bk_phBr L D c0 Yc M T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'bk_phBr 3))))
		(theorem F bkP4_k_bk_phBr_4 ((L D J T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phBr L D c0 J Xc T Q r m <-> bk_phBr L D c0 J Yc T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'bk_phBr 4))))
		(theorem F bkP4_k_bk_phBr_5 ((L D J M Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phBr L D c0 J M Xc Q r m <-> bk_phBr L D c0 J M Yc Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'bk_phBr 5))))
		(theorem F bkP4_k_bk_phBr_6 ((L D J M T class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phBr L D c0 J M T Xc r m <-> bk_phBr L D c0 J M T Yc r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (bkLc-cong bkLc-tab 'bk_phBr 6))))
		(theorem F bkP4_phBrI ((L D class) (c0 r m j M T q set) (K class))
			#"K = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_phBr L D c0 j M T q r m -> bk_ph L D c0 K r m"
			(mm1-proof
				(bkP3-phI 'bkP4_k_bk_phBr_3 'bkP4_k_bk_phBr_4 'bkP4_k_bk_phBr_5 'bkP4_k_bk_phBr_6
					(lambda (p) (list 'Lsyl 'orr (list 'Lsyl 'orr (list 'Lsyl 'orr (list 'Lsyl 'orr p))))))))
		(theorem F bkP4_nextBr ((L D class) (c0 r m k j M T q set) (C C1 class))
			#"bk_src L D -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (bk_size L j M T) -> bk_phBr L D c0 j M T C1 r m -> bk_ph L D c0 (ms k) r m"
			(mm1-proof (bkP3-next 'bkP4_phBrI 'bkP4_k_bk_phBr_6)))
		(theorem F bkP4_plusBr ((L D class) (c0 r m k j M T q set) (C N C1 class))
			#"bk_src L D -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pNat N -> pAdd C N = C1 -> paLT C1 (bk_size L j M T) -> paLT (pAdd k N) (bk_total L) /\ (bk_phBr L D c0 j M T C1 r m -> bk_ph L D c0 (pAdd k N) r m)"
			(mm1-proof (bkP3-plus 'bkP4_phBrI 'bkP4_k_bk_phBr_6)))
		(theorem F bkP4_mkBr ((L D class) (c0 set) (J M T Q class) (r m set) (bound x b d g w s c set))
			#"bk_node L J M T = ir_br x b d -> bk_here L D c0 J M T g w s m -> ir_look g x c -> (Q = mz \/ (Q = u1 /\ x_reg r x_rcx = c) \/ (Q = u2 /\ c = c1) \/ (Q = Tb1 u1 /\ (c = c1 /\ x_reg r x_rcx = bk_addr (bk_idx L J M u1 mz))) \/ (Q = u4 /\ c = cz) \/ (Q = Tb1 u2 /\ (c = cz /\ x_reg r x_rcx = bk_addr (bk_idx L J (ms M) mz mz)))) -> bk_phBr L D c0 J M T Q r m"
			(bkE 4
				(list 'Lsyl '(!! iex x)
					(list 'Lsyl '(!! iex b)
						(list 'Lsyl '(!! iex d)
							(list 'Lsyl '(!! iex g) (list 'Lsyl '(!! iex w) (list 'Lsyl '(!! iex s) (list 'Lsyl '(!! iex c) (list 'iand (list 'iand (bkA 4 1) (bkA 4 2)) (list 'iand (bkA 4 3) (bkA 4 4))))))))))))
		(theorem F bkP4_insBr ((L D J M T Q class) (bound x set) (b d set) (E (class x)))
			#"bk_node L J M T = ir_br x b d -> (Q = mz /\ E = bk_eLd x_rcx (bk_xa L (bk_en L J M T) x)) \/ (Q = u1 /\ E = bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) \/ (Q = u2 /\ E = bk_eMovI x_rcx (bk_addr (bk_idx L J M u1 mz))) \/ (Q = Tb1 u1 /\ E = bk_eJmp) \/ (Q = u4 /\ E = bk_eMovI x_rcx (bk_addr (bk_idx L J (ms M) mz mz))) \/ (Q = Tb1 u2 /\ E = bk_eJmp) -> bk_ins L D J M T Q E"
			(mm1-proof
				(let* ((EQ (lambda (p) (list 'Lsyl '(bi2i mSetEq) p))) (G '(Lsyl anr (Lsyl anr anr))))
					(let* ((X8 (EQ '(Lsyl anl (Lsyl anr anr)))) (B8 (EQ '(Lsyl anl anr))) (C8 (EQ 'anl)))
						(let*
							((CONG (list 'oreqd (list 'oreqd (list 'oreqd (list 'oreqd (list 'oreqd (list 'aneq2d (list 'Lsyl 'Teqeq2 (list 'Lsyl 'bkLc_k_bk_eLd_1 (list 'Lsyl 'bkLc_k_bk_xa_2 X8)))) 'biidd) 'biidd) 'biidd) 'biidd) 'biidd))
								(NE (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq X8 (list 'sylc 'ir_pairEq B8 C8)))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
								(bkE 2 (list 'Lsyl 'orr (list '!! 'put 'x8 (list 'exp (list '!! 'put 'b8 (list 'exp (list '!! 'put 'c8 (list 'exp (list 'iand (list 'mEqTrd (list 'Lsyl 'anl G) (list 'opsSym NE)) (list 'mpbird CONG (list 'Lsyl 'anr G)))))))))))))))))
		# The phases of a branch. Hypotheses: 1 ok, 2 configuration, 3 state, 4 memory, 5 rip, 6 slot index, 7-8 position,
		# 9 node, 10 here, 11 the bit, 12 the phase, then the phase facts
		(define (bkP4-BK n)
			(bkS_nApp 'bkP4_brK
				(list (list 'Lsyl 'anl (bkA n 1)) (list 'Lsyl 'anl (bkA n 7)) (list 'Lsyl 'anr (bkA n 7))
					(list 'Lsyl 'anl (bkA n 8)) (bkA n 9))))
		(define (bkP4-BL n c)
			(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bk_sizeBr (bkA n 9))) (list 'La1i (bkM-lt c 6))))
		(define (bkP4-BN n U c ph)
			(bkS_nApp 'bkP4_nextBr
				(list (U (list 'Lsyl 'anl (bkA n 1))) (U (bkA n 6)) (U (bkA n 7))
					(U (list 'Lsyl 'anl (bkA n 8))) (U (bkA n 12)) (list 'La1i (bkM-nat c))
					(list 'La1i (bkM-add c 1)) (U (bkP4-BL n (+ c 1))) ph)))
		(define (bkP4-BN%m n U c ph)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 1)))
						(lambda (%v20)
							(tac-bind (mm1-call U (bkA n 6))
								(lambda (%v21) (tac-bind (mm1-call U (bkA n 7)) (lambda (%v22) (tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 8))) (lambda (%v23) (tac-bind (mm1-call U (bkA n 12)) (lambda (%v24) (tac-bind (mm1-call U (bkP4-BL n (+ c 1))) (lambda (%v25) (tac-return (list %v20 %v21 %v22 %v23 %v24 (list 'La1i (bkM-nat c)) (list 'La1i (bkM-add c 1)) %v25 ph))))))))))))))
					(lambda (%v26) (tac-return (bkS_nApp 'bkP4_nextBr %v26))))))
		(define (bkP4-BM n U ph) (bkS_nApp 'bkP4_mkBr (list (U (bkA n 9)) (U (bkA n 10)) (U (bkA n 11)) ph)))
		(define (bkP4-BM%m n U ph)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (bkA n 9))
						(lambda (%v27)
							(tac-bind (mm1-call U (bkA n 10))
								(lambda (%v28) (tac-bind (mm1-call U (bkA n 11)) (lambda (%v29) (tac-return (list %v27 %v28 %v29 ph))))))))
					(lambda (%v30) (tac-return (bkS_nApp 'bkP4_mkBr %v30))))))
		(define (bkP4-BI n path)
			(bkS_nApp 'bkP4_insBr (list (bkA n 9) (bkP2-or path (list 'iand (bkA n 12) '(La1i mEqId))))))
		(define (bkP4-AR n th)
			(bkS_nApp (list '! th 'L 'D 'c0 'j 'M 'T 'g 'w 's 'm 'x 'b 'd 'c 'r)
				(list (bkA n 1) (list 'Lsyl 'anl (bkA n 7)) (list 'Lsyl 'anr (bkA n 7))
					(list 'Lsyl 'anl (bkP4-BK n)) (bkA n 10) (bkA n 9) (bkA n 11) (bkA n 13))))
		(theorem F bkP4_b0 ((L D class) (c0 tr p r m t k j M T q set) (bound x b d g w s c set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_br x b d -> bk_here L D c0 j M T g w s m -> ir_look g x c -> q = mz -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkA 12 i))) (U (lambda (x) (list 'Lsyl x '(Lsyl anl anl))))
						(BK (bkP4-BK 12)))
					(let*
						((ARG (list 'Lsyl 'anl (list 'Lsyl 'anr BK)))
							(FS (list 'Lsyl 'anr (list 'Lsyl 'anr BK))))
						(let*
							((XA (bkS_nApp 'bkK_xaLt (list (h 1) ARG FS)))
								(XV (bkS_nApp 'bkP4_argW1 (list (U (h 10)) (U ARG) (U (h 11)) 'anlr))))
							(let*
								((PH (bkP4-BM 12 U (bkP2-or '(orl orl orl orl orr) (list 'iand '(La1i mEqId) (list 'mEqTrd '(Lsyl anl anr) XV))))))
								(with-dummies (aux1) (bkE 12 (bkS_nApp 'bkK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-BI 12 '(orl orl orl orl orl)) (h 4) (list 'La1i (list 'iani (bkM-nat 1) (bkM-lt 1 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (bkP4-BN 12 U 0 PH)))))))))))))))
		(theorem F bkP4_b1 ((L D class) (c0 tr p r m t k j M T q set) (bound x b d g w s c set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_br x b d -> bk_here L D c0 j M T g w s m -> ir_look g x c -> q = u1 -> x_reg r x_rcx = c -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 13 i))) (U (lambda (x) (list 'Lsyl x 'anl))) (BK (bkP4-BK 13)))
					(let*
						((PL
								(bkS_nApp 'bkP4_plusBr (list (list 'Lsyl 'anl (h 1)) (h 6) (h 7) (list 'Lsyl 'anl (h 8)) (h 12) (list 'La1i (bkM-nat 1)) (list 'La1i (bkM-nat 3)) (list 'La1i (bkM-add 1 3)) (bkP4-BL 13 4))))
							(BIT
								(bkS_nApp 'bkP4_bitArg (list (h 10) (list 'Lsyl 'anl (list 'Lsyl 'anr BK)) (h 11)))))
						(let*
							((PH4 (bkP4-BM 13 U (bkP2-or '(orl orr) (list 'iand '(La1i mEqId) (list 'mEqTrd (list 'opsSym (U (h 13))) 'anr)))))
								(C1 (list 'Lmpd (U BIT) (list 'eord (list 'exp (list 'sylc 'absurd '(Lsyl anr anl) (list 'mEqTrd (U (U (h 13))) 'anr))) '(exp anr)))))
							(let*
								((PH2 (bkP4-BM 13 U (bkP2-or '(orl orl orl orr) (list 'iand '(La1i mEqId) C1)))))
								(with-dummies (aux1 aux2 aux3) (bkE 13 (bkS_nApp 'bkK_jrcxz (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-BI 13 '(orl orl orl orl orr)) (h 4) (list 'Lsyl 'anl PL) (list 'exp (list 'Lmpd PH4 (list 'Lsyl (list 'Lsyl 'anr PL) 'anl))) (list 'exp (bkP4-BN 13 U 1 PH2))))))))))))
		(theorem F bkP4_b2 ((L D class) (c0 tr p r m t k j M T q set) (bound x b d g w s c set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_br x b d -> bk_here L D c0 j M T g w s m -> ir_look g x c -> q = u2 -> c = c1 -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 13 i))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((PLT (bkS_nApp 'bkP4_phLt (list (list 'Lsyl 'anl (h 1)) (bkP4-AR 13 'bkP4_thenPh)))))
						(let*
							((PH3 (bkP4-BM 13 U (bkP2-or '(orl orl orr) (list 'iand '(La1i mEqId) (list 'iand (U (h 13)) '(Lsyl anl anr)))))))
							(with-dummies (aux1)
								(bkE 13 (bkS_nApp 'bkK_movI (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-BI 13 '(orl orl orl orr)) (h 4) (list 'La1i (bkM-nat 1)) (list 'La1i (bkM-lt 1 16)) (bkS_nApp 'bkP4_addrW (list (h 1) (list 'Lsyl 'anl PLT) (list 'Lsyl 'anr PLT))) (list '!! 'iald 'r2 (list 'exp (bkP4-BN 13 U 2 PH3))))))))))))
		(theorem F bkP4_b3 ((L D class) (c0 tr p r m t k j M T q set) (bound x b d g w s c set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_br x b d -> bk_here L D c0 j M T g w s m -> ir_look g x c -> q = Tb1 u1 -> c = c1 -> x_reg r x_rcx = bk_addr (bk_idx L j M u1 mz) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 14 i))))
					(refine
						(bkE 14
							(bkS_nApp 'bkP4_jmp
								(list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-BI 14 '(orl orl orr)) (h 4) (h 14) (bkP4-AR 14 'bkP4_thenPh))))))))
		(theorem F bkP4_b4 ((L D class) (c0 tr p r m t k j M T q set) (bound x b d g w s c set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_br x b d -> bk_here L D c0 j M T g w s m -> ir_look g x c -> q = u4 -> c = cz -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 13 i))) (U (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((PLT (bkS_nApp 'bkP4_phLt (list (list 'Lsyl 'anl (h 1)) (bkP4-AR 13 'bkP4_elsePh)))))
						(let*
							((PH5 (bkP4-BM 13 U (bkP2-or '(orr) (list 'iand '(La1i mEqId) (list 'iand (U (h 13)) '(Lsyl anl anr)))))))
							(with-dummies (aux1)
								(bkE 13 (bkS_nApp 'bkK_movI (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-BI 13 '(orl orr)) (h 4) (list 'La1i (bkM-nat 1)) (list 'La1i (bkM-lt 1 16)) (bkS_nApp 'bkP4_addrW (list (h 1) (list 'Lsyl 'anl PLT) (list 'Lsyl 'anr PLT))) (list '!! 'iald 'r2 (list 'exp (bkP4-BN 13 U 4 PH5))))))))))))
		(theorem F bkP4_b5 ((L D class) (c0 tr p r m t k j M T q set) (bound x b d g w s c set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_br x b d -> bk_here L D c0 j M T g w s m -> ir_look g x c -> q = Tb1 u2 -> c = cz -> x_reg r x_rcx = bk_addr (bk_idx L j (ms M) mz mz) -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 14 i))))
					(refine
						(bkE 14
							(bkS_nApp 'bkP4_jmp
								(list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-BI 14 '(orr)) (h 4) (h 14) (bkP4-AR 14 'bkP4_elsePh))))))))
		# Steps of a branch
		(theorem F pub bk_stepBr ((L D class) (c0 w tr p r m t k j M T q set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_phBr L D c0 j M T q r m -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((base (map (lambda (n) (list 'Lsyl (bkA 9 n) 'anl)) '(1 3 4 5 6 7 8 9))))
					(let*
						((A1
								(lambda (d . xs) (bkP2-cat (map (lambda (x) (list 'Lsyl x d)) (bkP2-cat base '((Lsyl anll anr) (Lsyl anlr anr) (Lsyl anrl anr)))) xs))))
						(let*
							((C2 (lambda (th) (list 'exp (bkS_nApp th (A1 'anl '(Lsyl anl anr) '(Lsyl anr anr))))))
								(C3 (lambda (th) (list 'exp (bkS_nApp th (A1 'anl '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anrr anr)))))))
							(refine
								(bkE 9 (bkP2-ex '(x b d g w9 s c) (list 'Lmpd '(Lsyl anrr anr) (list 'eord (list 'eord (list 'eord (list 'eord (list 'eord (list 'exp (bkS_nApp 'bkP4_b0 (A1 'anl 'anr))) (C2 'bkP4_b1)) (C2 'bkP4_b2)) (C3 'bkP4_b3)) (C2 'bkP4_b4)) (C3 'bkP4_b5)))))))))))
		# Phase 0 of every node kind holds for every bank
		(define (bkP4-wrap th vs body)
			(if (mm1-null? vs) body (list '!! th (car vs) (bkP4-wrap th (cdr vs) body))))
		(define (bkP4-z0 vs path)
			(bkP4-wrap 'eximd vs
				(list 'exp
					(list 'iand '(Lsyl anl anr) (list 'iand '(Lsyl anrl anr) (bkP2-or path 'anl))))))
		(theorem F bkP4_z0Imm ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"Q = mz -> bk_phImm L D c0 J M T Q r m -> bk_phImm L D c0 J M T Q r2 m"
			(bkP4-z0 '(f a k g w s v) '(orl)))
		(theorem F bkP4_z0Bin ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"Q = mz -> bk_phBin L D c0 J M T Q r m -> bk_phBin L D c0 J M T Q r2 m"
			(bkP4-z0 '(f x y k g w s va vb) '(orl orl orl orl)))
		(theorem F bkU_z0Lt ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"Q = mz -> bk_phLt L D c0 J M T Q r m -> bk_phLt L D c0 J M T Q r2 m"
			(bkP4-z0 '(f x y k g w s va vb) '(orl orl orl orl orl orl orl orl orl orl orl orl orl)))
		(theorem F bkP4_z0Mem ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"Q = mz -> bk_phMem L D c0 J M T Q r m -> bk_phMem L D c0 J M T Q r2 m"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				(bkP4-z0 '(f a k e x y g w s vt vi) '(orl orl orl orl orl))))
		(theorem F bkP4_z0Exit ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"Q = mz -> bk_phExit L D c0 J M T Q r m -> bk_phExit L D c0 J M T Q r2 m"
			(bkP4-z0 '(x g w s c) '(orl orl)))
		(theorem F bkP4_z0Br ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"Q = mz -> bk_phBr L D c0 J M T Q r m -> bk_phBr L D c0 J M T Q r2 m"
			(bkP4-z0 '(x b d g w s c) '(orl orl orl orl orl)))
		(theorem F bkP4_jz ((bound i set) (Q N class) (A B C P P2 P3 B2 (wff i)))
			#"E. i ((A /\ (Q = pAdd (pMul u2 i) u1 \/ (Q = pAdd (pMul u2 i) u2 /\ P))) /\ B) \/ E. i ((C /\ (Q = pAdd (pMul u2 (pAdd N i)) u1 \/ (P2 /\ (Q = pAdd (pMul u2 (pAdd N i)) u2 /\ P3)))) /\ B2) -> ~ Q = mz"
			(let*
				((O '(mpbird (noteqd (Lsyl Teqeq1 Lid)) (La1i bkL_nzO)))
					(E '(mpbird (noteqd (Lsyl Teqeq1 Lid)) (La1i bkL_nzE))))
				(list 'eori (list '!! 'eex 'i (list 'Lsyl (list 'eori O (list 'Lsyl E 'anl)) '(Lsyl anr anl)))
					(list '!! 'eex 'i
						(list 'Lsyl (list 'eori O (list 'Lsyl E '(Lsyl anl anr))) '(Lsyl anr anl))))))
		(theorem F bkP4_z0Jmp ((L D class) (c0 set) (J M T Q class) (r r2 m set))
			#"Q = mz -> bk_phJmp L D c0 J M T Q r m -> bk_phJmp L D c0 J M T Q r2 m"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				(bkP4-wrap 'eximd '(x a S g w s v)
					(list 'exp
						(list 'iand '(Lsyl anl anr)
							(list 'iand '(Lsyl anrl anr)
								(list 'Lsyl 'orl '(Lmpd (Lsyl anrr anr) (eord (exp anr) (exp (sylc absurd (Lsyl bkP4_jz (Lsyl anr anr)) (Lsyl anl anl))))))))))))
		(theorem F bkP4_add0 ((A B class)) #"pNat A -> pNat B -> pAdd A B = mz -> B = mz"
			(bkE 3
				(list 'Lmpd (list 'Lsyl 'bkS_TzeroLe (bkA 3 2))
					(list 'eord '(exp (Lsyl Teqcom anr))
						(list 'exp
							(list 'sylc 'absurd (list 'sylc 'bkL_nz (list 'anwl (bkA 3 1)) 'anr)
								(list 'anwl (bkA 3 3))))))))
		(theorem F bkP4_ph0 ((L D class) (c0 r r2 m set)) #"bk_ph L D c0 mz r m -> bk_ph L D c0 mz r2 m"
			(mm1-proof
				(let* ((S '(La1i bkS_sumNat)) (nq '(word_belowNat (Lsyl anrr anlr))))
					(let*
						((S1
								(bkS_nApp 'bkP4_add0 (list S (list 'sylc 'pAddNat S (list 'sylc 'pAddNat S nq)) '(opsSym anll)))))
						(let* ((S2 (bkS_nApp 'bkP4_add0 (list S (list 'sylc 'pAddNat S nq) S1))))
							(let*
								((QZ (bkS_nApp 'bkP4_add0 (list S nq S2))) (Z (lambda (th) (list 'Lsyl th QZ))))
								(refine (bkP4-wrap 'eximi '(j M T q) (list 'iand 'anl (list 'Lmpd 'anr (list 'orimd (list 'orimd (Z 'bkP4_z0Imm) (list 'orimd (Z 'bkP4_z0Bin) (Z 'bkU_z0Lt))) (list 'orimd (Z 'bkP4_z0Mem) (list 'orimd (Z 'bkP4_z0Exit) (list 'orimd (Z 'bkP4_z0Jmp) (Z 'bkP4_z0Br)))))))))))))))
		# The entry `mov rax, 0`
		(theorem F pub bk_stepEntry ((L D class) (c0 w tr p r m t set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = x_entry -> bk_ph L D c0 mz r m -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 7 i))) (LF (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))))
					(let*
						((EXIT
								(list '!! 'iald 'b (list 'mpbird (list 'noteqd (bkS_nApp 'bkK_exitC (list '(La1i mEqId) (h 6) '(La1i mEqId)))) (list 'Lsyl 'anl (sApp '(! bk_entryNoSys L D m r b n9 s9 b9 z9 d9 e9) (h 1) (h 5))))))
							(EMIT
								(list 'mpbird (list 'noteqd (list '!! 'exeqd 'p2 (list '!! 'exeqd 'r2 (list '!! 'exeqd 'b (list '!! 'exeqd 'z (list '!! 'exeqd 'd (list '!! 'exeqd 'e (list 'Lsyl 'bkP4_emitP (h 6))))))))) (list 'Lsyl 'anr (sApp '(! bk_entryNoSys L D m r mz p2 r2 b z d e) (h 1) (h 5)))))
							(EX
								(sApp 'bk_entryIns (LF (h 1)) (LF (h 5)) (list 'mpbid (list 'Lsyl 'bkP4_insP (LF (h 6))) '(Lsyl anr anl))))
							(LT0 (list 'Lsyl 'anr (bkS_nApp 'bkP4_phLt (list (list 'Lsyl 'anl (h 1)) (h 7))))))
						(let*
							((P0 (list 'Lsyl 'anll EX)) (MM (list 'opsSym (list 'Lsyl 'anlr EX)))
								(AW (bkS_nApp 'bkP4_addrW (list (LF (h 1)) '(La1i pZeroNat) (LF LT0)))))
							(let*
								((ST (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 MM) (bkS_nApp 'bkK_stMov (list (list 'Lsyl 'anll (LF (h 4))) (list 'mpbird (list 'Lsyl 'bkK_wordC P0) AW) (list 'Lsyl 'anr (LF (h 4))) '(La1i entryZeroWord) (list 'Lsyl 'anr EX))))) (PH2 (list 'mpbid (list 'Lsyl 'bkK_phM MM) (list 'Lsyl '(! bkP4_ph0 L D c0 r r2 m) (LF (h 7))))))
								(let* ((POS (list '!! 'opsUseNat 'k2 '(La1i pZeroNat) (bkS_nApp 'bkK_posSlot (list (list 'mEqTrd (list 'anwl P0) (list 'Lsyl 'bkLc_k_bk_addr_0 '(opsSym anrr))) (list 'mpbid (list 'Lsyl 'bkK_phC '(opsSym anrr)) (list 'anwl PH2))))))) (let* ((INV (bkS_nApp 'bkK_invI (list 'anr ST (list 'mpbid (list 'Lsyl 'bkK_mM MM) (LF (h 5))) POS)))) (with-dummies (aux1 aux2) (bkE 7 (bkS_nApp 'bkK_next (list (h 3) EXIT EMIT (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list '!! 'iald 't3 (list 'exp INV))))))))))))))))))
		# The NOP padding from offset `J`: octet `J` is a NOP, and the padding also starts at `J + 1`
		(theorem F bkP4_nopAt ((E class) (j set) (bound i set))
			#"A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at E i = bk_nopB) -> pNat j -> paLT j bk_ten -> x_at E j = bk_nopB"
			(mm1-proof
				(let* ((IE '(Lsyl (bi2i mSetEq) (Lsyl anl anll))))
					(refine
						(list '!! 'get 'i
							(list 'exp
								(list 'exp (list 'exp (list 'mEqTrd (list 'opsSym (list 'Lsyl 'x_atCong IE)) (list 'Lmpd (list 'mpbird (list 'Lsyl 'word_ltCongL IE) 'anr) (list 'Lmpd (list 'mpbird (list 'noteqd (list 'Lsyl 'word_ltCongL IE)) '(Lsyl ordIrrefl anlr)) (list 'Lmpd (list 'mpbird (list 'Lsyl 'bNatCong IE) 'anlr) '(Lsyl anr anll)))))))))))))
		(theorem F bkP4_nopSh ((E J class) (bound i set))
			#"pNat J -> A. i (pNat i -> ~ paLT i J -> paLT i bk_ten -> x_at E i = bk_nopB) -> A. i (pNat i -> ~ paLT i (pAdd J u1) -> paLT i bk_ten -> x_at E i = bk_nopB)"
			(mm1-proof
				(let* ((A '(Lsyl anl (Lsyl anl anll))) (P '(Lsyl anr (Lsyl anl anll))) (NI '(Lsyl anr anll)))
					(let*
						((LT
								(list 'exp (list 'bkS_Tsyl3 'ordTrans (list 'Lsyl NI 'anl) 'anr (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'bkS_nadd1 (list 'Lsyl A 'anl))) (list 'Lsyl 'ordLtSuccSelf (list 'Lsyl A 'anl)))))))
						(refine
							(list '!! 'alimd 'i
								(list 'exp (list 'exp (list 'exp (list 'exp (list 'Lmpd 'anr (list 'Lmpd (list 'mtd 'anlr LT) (list 'Lmpd NI P)))))))))))))
		# A NOP of the padding
		(theorem F pub bk_stepPad ((L D class) (c0 w tr p r m t k j set) (bound i set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> word_below (bk_total L) k -> pNat j -> paLT j bk_ten -> p = pAdd (bk_addr k) j -> bytes_seq (x_at (bk_E L D) k) bk_ten -> A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (bk_E L D) k) i = bk_nopB) -> bk_ph L D c0 (ms k) r m -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (n) (bkA 12 n))) (W (lambda (x) (list 'Lsyl x 'anll)))
						(V (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((nk (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (h 6)))) (lk (list 'Lsyl 'anr (h 6)))
							(nj (h 7)))
						(let*
							((SLOT (list 'Lsyl 'anl (bkS_nApp 'bk_slotAt (list (h 1) (h 5) nk lk))))
								(npa (list 'Lsyl 'bk_addrNat nk))
								(NJ (bkS_nApp 'bkP4_nopAt (list (h 11) (h 7) (h 8))))
								(nj1 (list 'sylc 'pAddNat nj '(La1i tu1)))
								(NS (lambda (ds) (cons '! (cons 'bk_nopNoSys (bkP2-cat '(m (bk_addr k) (x_at (bk_E L D) k) j r) (list (if (mm1-equal? (car ds) 'p2) 'mz 'b)) ds))))))
							(let* ((NSY (lambda (ds) (sApp (NS ds) SLOT npa (h 7) (h 8) NJ))))
								(let* ((EXIT (list '!! 'iald 'b (list 'mpbird (list 'noteqd (bkS_nApp 'bkK_exitC (list '(La1i mEqId) (h 9) '(La1i mEqId)))) (list 'Lsyl 'anl (NSY '(n9 s9 b9 z9 d9 e9)))))) (EMIT (list 'mpbird (list 'noteqd (list '!! 'exeqd 'p2 (list '!! 'exeqd 'r2 (list '!! 'exeqd 'b (list '!! 'exeqd 'z (list '!! 'exeqd 'd (list '!! 'exeqd 'e (list 'Lsyl 'bkP4_emitP (h 9))))))))) (list 'Lsyl 'anr (NSY '(p2 r2 b z d e))))) (INSJ (list 'mpbid (list 'Lsyl 'bkP4_insP (W (h 9))) '(Lsyl anr anl)))) (let* ((EX (sApp 'bk_exNop (W SLOT) (W npa) (W (h 7)) (W (h 8)) (W NJ) INSJ))) (let* ((R2 (list 'Lsyl 'anlr EX)) (MM (list 'opsSym (list 'Lsyl 'anr EX)))) (let* ((PJ1 (list 'mEqTrd (list 'Lsyl 'anll EX) (list 'Daddass (W npa) (W nj) '(La1i tu1)))) (PH2 (list 'mpbid (list 'Lsyl 'bkK_phM MM) (list 'mpbid (list 'Lsyl 'bkK_phR (list 'opsSym R2)) (W (h 12))))) (MEM2 (list 'mpbid (list 'Lsyl 'bkK_mM MM) (W (h 5)))) (ST (lambda (wd) (list 'mpbid (list 'Lsyl 'bkK_k_x_state_0 (V MM)) (bkS_nApp 'bkK_stSame (list (V (list 'Lsyl 'anll (W (h 4)))) wd (V (list 'Lsyl 'anr (W (h 4)))) (V R2))))))) (let* ((INV (lambda (wd pos) (bkS_nApp 'bkK_invI (list '(Lsyl anr anl) (ST wd) (V MEM2) pos)))) (RW (bkS_nApp 'bkK_ripLt (list (V (W (h 1))) (V (W nk)) (V (W lk)) (V (W nj1)) 'anr))) (RT (bkS_nApp 'bkK_ripTen (list (V (W (h 1))) (V (W nk)) (V (W lk)))))) (let* ((CLT (list 'exp (INV (list 'mpbird (list 'Lsyl 'bkK_wordC (V PJ1)) (list 'sylc 'bkK_31w (list 'Lsyl 'anl RW) (list 'Lsyl 'anr RW))) (bkS_nApp 'bkK_posPad (list (V (W (h 6))) (V (W nj1)) 'anr (V PJ1) (V (W (h 10))) (V (W (bkS_nApp 'bkP4_nopSh (list (h 7) (h 11))))) (V PH2)))))) (CEQ (let* ((P10 (list 'mEqTrd (V PJ1) '(Lsyl Taddeq2 anr)))) (list 'exp (INV (list 'mpbird (list 'Lsyl 'bkK_wordC P10) (list 'sylc 'bkK_31w (list 'Lsyl 'anl RT) (list 'Lsyl 'anr RT))) (list '!! 'opsUseNat 'k2 (list 'Lsyl 'pSuccNat (V (W nk))) (bkS_nApp 'bkK_posSlot (list (list 'mEqTrd (list 'anwl P10) (list 'mEqTrd (list 'Lsyl 'bk_addrSucc (list 'anwl (V (W nk)))) (list 'Lsyl 'bkLc_k_bk_addr_0 '(opsSym anrr)))) (list 'mpbid (list 'Lsyl 'bkK_phC '(opsSym anrr)) (list 'anwl (V PH2)))))))))) (CGT (let* ((vj (V (W nj))) (vlt (V (W (h 8)))) (tn '(La1i bkL_tenNat))) (list 'exp (list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc tn vj) (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'bkS_nadd1 vj)) 'anr)) (list 'eord (list 'exp (list 'sylc 'absurd (list 'anwl (list 'sylc 'bkK_asym vj vlt)) 'anr)) (list 'exp (list 'sylc 'absurd (list 'La1i '(ax_mp bkL_tenNat ordIrrefl)) (list 'mpbid (list 'Lsyl 'word_ltCongL '(opsSym anr)) (list 'anwl vlt)))))))))) (let* ((TRANS (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list '!! 'iald 't3 (list 'exp (list 'Lmpd (list 'sylc 'bkS_Ttri '(La1i bkL_tenNat) (W nj1)) (list 'eord (list 'eord CEQ CLT) CGT)))))))))) (with-dummies (aux1 aux2 aux3 aux4) (bkE 12 (bkS_nApp 'bkK_next (list (h 3) EXIT EMIT TRANS)))))))))))))))))
		# Address 0 holds no instruction
		(theorem F pub bk_stepDead ((L D class) (c0 w tr p r m t set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = mz -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 6 i))))
					(let*
						((DN
								(lambda (N S M2 B) (list 'La1i (if (mm1-equal? N 'p2) (list '! 'bk_deadNo 'm 'r N S M2 B 'n9 's9 'b9 'z9 'd9 'e9) (list '! 'bk_deadNo 'm 'r N S M2 B 'p2 'r2 'b 'z 'd 'e)))))
							(DX (list 'La1i '(! bk_deadNo m r m m m b n9 s9 b9 z9 d9 e9))))
						(with-dummies (aux1)
							(bkE 6
								(bkS_nApp 'bkK_next (list (h 3) (list '!! 'iald 'b (list 'mpbird (list 'noteqd (bkS_nApp 'bkK_exitC (list '(La1i mEqId) (h 6) '(La1i mEqId)))) (list 'Lsyl 'anl (list 'Lsyl 'anr DX)))) (list 'mpbird (list 'noteqd (list '!! 'exeqd 'p2 (list '!! 'exeqd 'r2 (list '!! 'exeqd 'b (list '!! 'exeqd 'z (list '!! 'exeqd 'd (list '!! 'exeqd 'e (list 'Lsyl 'bkP4_emitP (h 6))))))))) (list 'Lsyl 'anr (list 'Lsyl 'anr (DN 'm 'm 'm 'm)))) (list '!! 'iald 'p2 (list '!! 'iald 'r2 (list '!! 'iald 'm2 (list 'exp (list 'sylc 'absurd (list 'Lsyl 'anl (DN 'p2 'r2 'm2 'm)) (list 'mpbid (list 'Lsyl 'bkP4_insP (list 'Lsyl (h 6) 'anl)) 'anr))))))))))))))
		# Jump phases: intro, next slot, builders of the three phase families, slots
		(theorem F bkP4_k_bk_phJmp_3 ((L D M T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phJmp L D c0 Xc M T Q r m <-> bk_phJmp L D c0 Yc M T Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'bk_phJmp 3))))
		(theorem F bkP4_k_bk_phJmp_4 ((L D J T Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phJmp L D c0 J Xc T Q r m <-> bk_phJmp L D c0 J Yc T Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'bk_phJmp 4))))
		(theorem F bkP4_k_bk_phJmp_5 ((L D J M Q class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phJmp L D c0 J M Xc Q r m <-> bk_phJmp L D c0 J M Yc Q r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'bk_phJmp 5))))
		(theorem F bkP4_k_bk_phJmp_6 ((L D J M T class) (c0 r m set) (Xc Yc class))
			#"Xc = Yc -> (bk_phJmp L D c0 J M T Xc r m <-> bk_phJmp L D c0 J M T Yc r m)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(bkLc-cong bkLc-tab 'bk_phJmp 6))))
		(theorem F bkP4_k_bk_jarg_5 ((L D S a class) (g set) (X Xc Yc class))
			#"Xc = Yc -> (bk_jarg L D S a g Xc X <-> bk_jarg L D S a g Yc X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'bk_jarg 5))))
		(theorem F bkP4_phJmpI ((L D class) (c0 r m j M T q set) (K class))
			#"K = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_phJmp L D c0 j M T q r m -> bk_ph L D c0 K r m"
			(mm1-proof
				(bkP3-phI 'bkP4_k_bk_phJmp_3 'bkP4_k_bk_phJmp_4 'bkP4_k_bk_phJmp_5 'bkP4_k_bk_phJmp_6
					(lambda (p) (list 'Lsyl 'orr (list 'Lsyl 'orr (list 'Lsyl 'orr (list 'Lsyl 'orl p))))))))
		(theorem F bkP4_nextJ ((L D class) (c0 r m k j M T q set) (C C1 class))
			#"bk_src L D -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (bk_size L j M T) -> bk_phJmp L D c0 j M T C1 r m -> bk_ph L D c0 (ms k) r m"
			(mm1-proof (bkP3-next 'bkP4_phJmpI 'bkP4_k_bk_phJmp_6)))
		# The jump's fixed parts: node, target argument, source, some frame, world, target value
		(define bkP4-J6
			(let* ((h (lambda (i) (bkA 7 i))))
				(list 'iand (list 'iand (list 'iand (h 1) (h 2)) (list 'iand (list 'iand (h 3) (h 4)) (h 5)))
					(list 'iand (h 6) (h 7)))))
		(define bkP4-Jx '(x a S g w s v))
		(define (bkP4-iexs vs body)
			(if (mm1-null? vs) body (list 'Lsyl (list '!! 'iex (car vs)) (bkP4-iexs (cdr vs) body))))
		(theorem F bkP4_mkJ
			((L D class) (c0 set) (J M T Q class) (r m set) (bound x a S g w s v m0 i t X set))
			#"bk_node L J M T = ir_jmp x a -> bk_arg L J M T x (ir_tCode S) -> bk_srcAt L c0 J (bk_node L J M T) g w s -> E. m0 bk_frame L D J M T g m0 -> bk_world L D w m -> ir_look g x v -> (Q = mz /\ bk_frame L D J M T g m) \/ (x_reg r x_rcx = bk_cv L v /\ ( E. i ((word_below (bk_len a) i /\ (Q = pAdd (pMul u2 i) u1 \/ (Q = pAdd (pMul u2 i) u2 /\ E. X (bk_jarg L D S a g i X /\ x_reg r x_rax = X)))) /\ (bk_frame L D J M T g m /\ A. t A. X (word_below i t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L (pAdd (bk_en L J M T) t)) X))) \/ E. i (((pNat i /\ ~ paLT (bk_len a) i) /\ (Q = pAdd (pMul u2 (pAdd (bk_len a) i)) u1 \/ (paLT i (bk_len a) /\ (Q = pAdd (pMul u2 (pAdd (bk_len a) i)) u2 /\ E. X (bk_jarg L D S a g i X /\ x_reg r x_rax = X))))) /\ A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t i -> a64_rd m (bk_ca L t) X) /\ (~ paLT t i -> a64_rd m (bk_ca L (pAdd (bk_en L J M T) t)) X))))) -> bk_phJmp L D c0 J M T Q r m"
			(bkE 7 (bkP4-iexs bkP4-Jx bkP4-J6)))
		# The two argument copy families at index `I`
		(theorem F bkP4_jxC ((L D S a class) (g r set) (I I2 class) (bound X set))
			#"I = I2 -> (E. X (bk_jarg L D S a g I X /\ x_reg r x_rax = X) <-> E. X (bk_jarg L D S a g I2 X /\ x_reg r x_rax = X))"
			'(!! exeqd X @ aneq1d @ Lsyl bkP4_k_bk_jarg_5 Lid))
		(theorem F bkP4_jtA ((L D S a class) (g m set) (E I I2 class) (bound t X set))
			#"I = I2 -> (A. t A. X (word_below I t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L (pAdd E t)) X) <-> A. t A. X (word_below I2 t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L (pAdd E t)) X))"
			'(!! aleqd t @ !! aleqd X @ imeq1d @ Lsyl xBelowBound Lid))
		(theorem F bkP4_jtB ((L D S a class) (g m set) (E I I2 class) (bound t X set))
			#"I = I2 -> (A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t I -> a64_rd m (bk_ca L t) X) /\ (~ paLT t I -> a64_rd m (bk_ca L (pAdd E t)) X)) <-> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t I2 -> a64_rd m (bk_ca L t) X) /\ (~ paLT t I2 -> a64_rd m (bk_ca L (pAdd E t)) X)))"
			'(!! aleqd t @ !! aleqd X @ imeq2d @ imeq2d @ aneqd (imeq1d @ Lsyl ordLtCongR Lid)
				(imeq1d @ noteqd @ Lsyl ordLtCongR Lid)))
		(def F local bkP4_fA ((L D S a class) (g set) (J M T Q class) (r m set) (dummy X i t set)) wff
			#"E. i ((word_below (bk_len a) i /\ (Q = pAdd (pMul u2 i) u1 \/ (Q = pAdd (pMul u2 i) u2 /\ E. X (bk_jarg L D S a g i X /\ x_reg r x_rax = X)))) /\ (bk_frame L D J M T g m /\ A. t A. X (word_below i t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L (pAdd (bk_en L J M T) t)) X)))")
		(def F local bkP4_fB ((L D S a class) (g set) (J M T Q class) (r m set) (dummy X i t set)) wff
			#"E. i (((pNat i /\ ~ paLT (bk_len a) i) /\ (Q = pAdd (pMul u2 (pAdd (bk_len a) i)) u1 \/ (paLT i (bk_len a) /\ (Q = pAdd (pMul u2 (pAdd (bk_len a) i)) u2 /\ E. X (bk_jarg L D S a g i X /\ x_reg r x_rax = X))))) /\ A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t i -> a64_rd m (bk_ca L t) X) /\ (~ paLT t i -> a64_rd m (bk_ca L (pAdd (bk_en L J M T) t)) X)))")
		(theorem F bkP4_jA ((L D S a class) (g set) (J M T Q class) (r m set) (I class) (bound t X set))
			#"pNat I -> paLT I (bk_len a) -> (Q = pAdd (pMul u2 I) u1 \/ (Q = pAdd (pMul u2 I) u2 /\ E. X (bk_jarg L D S a g I X /\ x_reg r x_rax = X))) -> bk_frame L D J M T g m -> A. t A. X (word_below I t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L (pAdd (bk_en L J M T) t)) X) -> bkP4_fA L D S a g J M T Q r m"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 5 k))) (U (lambda (x) (list 'Lsyl x 'anl))) (EQ 'anrr))
					(let*
						((QC (lambda (c) (list 'Lsyl 'Teqeq2 (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 EQ))))))
						(let*
							((DQ (list 'mpbird (list 'oreqd (QC 1) (list 'aneqd (QC 2) (list 'Lsyl 'bkP4_jxC EQ))) (U (h 3))))
								(AT (list 'mpbird (list 'Lsyl 'bkP4_jtA EQ) (U (h 5))))
								(WB (list 'iand 'anrl (list 'mpbird (list 'Lsyl 'word_ltCongL EQ) (U (h 2))))))
							(refine
								(bkE 5 (list '!! 'opsUseNat 'i (h 1) (list 'Lsyl '(!! iex i) (list 'iand (list 'iand WB DQ) (list 'iand (U (h 4)) AT)))))))))))
		(theorem F bkP4_jB ((L D S a class) (g set) (J M T Q class) (r m set) (I class) (bound t X set))
			#"pNat I -> ~ paLT (bk_len a) I -> (Q = pAdd (pMul u2 (pAdd (bk_len a) I)) u1 \/ (paLT I (bk_len a) /\ (Q = pAdd (pMul u2 (pAdd (bk_len a) I)) u2 /\ E. X (bk_jarg L D S a g I X /\ x_reg r x_rax = X)))) -> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t I -> a64_rd m (bk_ca L t) X) /\ (~ paLT t I -> a64_rd m (bk_ca L (pAdd (bk_en L J M T) t)) X)) -> bkP4_fB L D S a g J M T Q r m"
			(mm1-proof
				(let* ((h (lambda (k) (bkA 4 k))) (U (lambda (x) (list 'Lsyl x 'anl))) (EQ 'anrr))
					(let*
						((QC
								(list 'Lsyl 'Teqeq2 (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 (list 'Lsyl 'Taddeq2 EQ)))))
							(LC (list 'Lsyl 'ordLtCongR EQ)))
						(let*
							((DQ (list 'mpbird (list 'oreqd QC (list 'aneqd (list 'Lsyl 'word_ltCongL EQ) (list 'aneqd QC (list 'Lsyl 'bkP4_jxC EQ)))) (U (h 3))))
								(AT (list 'mpbird (list 'Lsyl 'bkP4_jtB EQ) (U (h 4))))
								(NL (list 'mpbird (list 'noteqd LC) (U (h 2)))))
							(refine
								(bkE 4 (list '!! 'opsUseNat 'i (h 1) (list 'Lsyl '(!! iex i) (list 'iand (list 'iand (list 'iand '(Lsyl indNatCv anrl) NL) DQ) AT))))))))))
		# The target of a jump is read from its frame cell as the block address
		(theorem F bkP4_encC ((L D X class) (S set)) #"bk_enc L D (ir_tCode S) X = bk_cv L X"
			(with-dummies (aux1 aux2)
				'(ax_mp (!! put1 s @ opsSym @ sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) Lid)) wr_iteT)))
		(theorem F bkP4_argC ((L D J M T class) (g m x v x2 S set))
			#"bk_frame L D J M T g m -> bk_arg L J M T x (ir_tCode S) -> ir_look g x v -> a64_rd m (bk_xa L (bk_en L J M T) x) x2 -> x2 = bk_cv L v"
			(bkE 4
				(list 'Lmpd (list 'sylc 'bkS_jArgF (bkA 4 1) (bkA 4 2))
					(list '!! 'opsElim 'v2
						(list 'exp
							(list 'mEqTrd (list 'sylc 'bk_rdFun (list 'anwl (bkA 4 4)) '(Lsyl anrr anr)) (list 'mEqTrd '(La1i bkP4_encC) (list 'Lsyl 'bkLc_k_bk_cv_1 (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'ir_lookFun '(Lsyl anl anr) (list 'anwl (bkA 4 3))))))))))))
		(theorem F bkP4_k_jcode2 ((L N Q E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L N Xc Q E <-> bk_jcode L N Yc Q E)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'bk_jcode 2))))
		(theorem F bkP4_insJ ((L D J M T Q class) (bound x a set) (E (class x a)))
			#"bk_node L J M T = ir_jmp x a -> (Q = mz /\ E = bk_eLd x_rcx (bk_xa L (bk_en L J M T) x)) \/ bk_jcode L (bk_en L J M T) a Q E \/ (Q = pAdd (pMul u4 (bk_len a)) u1 /\ E = bk_eJmp) -> bk_ins L D J M T Q E"
			(mm1-proof
				(let* ((EQ (lambda (p) (list 'Lsyl '(bi2i mSetEq) p))) (G '(Lsyl anr anr)))
					(let* ((X8 (EQ '(Lsyl anl anr))) (A8 (EQ 'anl)))
						(let*
							((CONG (list 'oreqd (list 'oreqd (list 'aneq2d (list 'Lsyl 'Teqeq2 (list 'Lsyl 'bkLc_k_bk_eLd_1 (list 'Lsyl 'bkLc_k_bk_xa_2 X8)))) (list 'Lsyl 'bkP4_k_jcode2 A8)) (list 'aneq1d (list 'Lsyl 'Teqeq2 (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 (list 'Lsyl 'bkLc_k_bk_len_0 A8)))))))
								(NE (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq X8 A8))))
							(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
								(bkE 2 (list 'Lsyl 'orl (list 'Lsyl 'orr (list '!! 'put 'x8 (list 'exp (list '!! 'put 'a8 (list 'exp (list 'iand (list 'mEqTrd (list 'Lsyl 'anl G) (list 'opsSym NE)) (list 'mpbird CONG (list 'Lsyl 'anr G))))))))))))))))
		(theorem F bkP4_jc ((L N A Q E class) (i set))
			#"word_below (bk_len A) i -> (Q = pAdd (pMul u2 i) u1 /\ E = bk_eLd x_rax (bk_xa L N (bk_at A i))) \/ (Q = pAdd (pMul u2 i) u2 /\ E = bk_eSt x_rax (bk_ca L (pAdd N i))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) i)) u1 /\ E = bk_eLd x_rax (bk_ca L (pAdd N i))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) i)) u2 /\ E = bk_eSt x_rax (bk_ca L i)) -> bk_jcode L N A Q E"
			(mm1-proof
				(let* ((TI '(Lsyl (bi2i mSetEq) anl)) (H (lambda (k) (list 'Lsyl (bkA 2 k) 'anr))))
					(let*
						((QC (lambda (f) (list 'Lsyl 'Teqeq2 (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 f)))))
							(AN (list 'Lsyl 'Taddeq2 TI))
							(EC (lambda (e f) (list 'Lsyl 'Teqeq2 (list 'Lsyl e f)))))
						(let*
							((CONG (list 'oreqd (list 'oreqd (list 'oreqd (list 'aneqd (QC TI) (EC 'bkLc_k_bk_eLd_1 (list 'Lsyl 'bkLc_k_bk_xa_2 (list 'Lsyl 'bkS_fatCong TI)))) (list 'aneqd (QC TI) (EC 'bkLc_k_bk_eSt_1 (list 'Lsyl 'bkLc_k_bk_ca_1 AN)))) (list 'aneqd (QC AN) (EC 'bkLc_k_bk_eLd_1 (list 'Lsyl 'bkLc_k_bk_ca_1 AN)))) (list 'aneqd (QC AN) (EC 'bkLc_k_bk_eSt_1 (list 'Lsyl 'bkLc_k_bk_ca_1 TI))))))
							(refine
								(bkE 2 (list '!! 'put 't (list 'exp (list 'iand (list 'mpbird '(Lsyl xBelowIdx anl) (H 1)) (list 'mpbird CONG (H 2))))))))))))
		# Argument `i` of a supported jump: its frame cell is below `2^31`, and the value read there is its `bk_jarg`
		(theorem F bkP4_k_rd1 ((M X Xc Yc class)) #"Xc = Yc -> (a64_rd M Xc X <-> a64_rd M Yc X)"
			(mm1-proof (bkLc-cong bkLc-tab 'a64_rd 1)))
		(define (bkP4-jI n body)
			(let* ((jq (sH n 1)) (wb (sH n 2)))
				(let*
					((WBS
							(list 'mpbid
								(list 'Lsyl 'xBelowBound (list 'Lsyl 'bkS_listLen (list 'Lsyl 'anll jq))) wb)))
					(list 'Lmpd
						(sApp 'bkS_fslot '(La1i bkL_lenNat) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl WBS))
							(list 'Lsyl 'anr WBS))
						(sElim '(k8)
							(list 'Lmpd
								(list 'Lmpd '(Lsyl anrl anr) (list 'Lmpd (list 'Lsyl WBS 'anl) (list 'Lsyl 'eal (list 'Lsyl 'eal (list 'Lsyl 'anr (sUp 1 jq))))))
								(sElim '(y p8) body)))))))
		(define bkP4-jXE '(Lsyl bkLc_k_bk_xa_2 (Lsyl bkS_nthAt (Lsyl anll anr))))
		(theorem F bkP4_jXa ((L D J M T class) (a S set) (bound i set))
			#"bkS_jQ L J M T a S -> word_below (bk_len a) i -> bk_ok L D -> ~ paLT bk_fs (bk_en L J M T) -> pNat (bk_xa L (bk_en L J M T) (bk_at a i)) /\ paLT (bk_xa L (bk_en L J M T) (bk_at a i)) u80000000"
			(mm1-proof
				(let* ((XY (bkS_nApp 'bkK_xaLt (list (sUp 2 (sH 4 3)) '(Lsyl anr anr) (sUp 2 (sH 4 4))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						(sExps 4
							(bkP4-jI 4
								(list 'iand (list 'mpbird (list 'Lsyl 'bNatCong bkP4-jXE) (list 'Lsyl 'anl XY)) (list 'mpbird (list 'Lsyl 'word_ltCongL bkP4-jXE) (list 'Lsyl 'anr XY)))))))))
		(theorem F bkP4_jArgX ((L D J M T class) (a S g m x2 set) (bound i set))
			#"bkS_jQ L J M T a S -> word_below (bk_len a) i -> bk_frame L D J M T g m -> a64_rd m (bk_xa L (bk_en L J M T) (bk_at a i)) x2 -> bk_jarg L D S a g i x2"
			(mm1-proof
				(let* ((RD (list 'mpbid (list 'Lsyl 'bkP4_k_rd1 (list 'anwl bkP4-jXE)) (sUp 3 (sH 4 4)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
						(sExps 4
							(bkP4-jI 4
								(list 'Lmpd (sApp 'bkS_jArgF (sUp 2 (sH 4 3)) '(Lsyl anr anr)) (sElim '(u9) (bkP4-iexs '(y u9 k8 p8) (list 'iand (list 'iand '(Lsyl anll (Lsyl anr anl)) '(Lsyl anl anr)) (list 'iand (list 'iand '(Lsyl anrl (Lsyl anr (Lsyl anl anl))) '(Lsyl anlr (Lsyl anr anl))) (list 'sylc 'bk_rdFun RD '(Lsyl anrr anr)))))))))))))
		# The phases of a jump. Hypotheses: 1 ok, 2 configuration, 3 state, 4 memory, 5 rip, 6 slot index, 7-8 position,
		# 9 node, 10 target argument, 11 source, 12 some frame, 13 world, 14 target value, 15 the phase, then the phase facts
		(define (bkP4-JQ n)
			(bkS_nApp 'bkS_jQS
				(list (list 'Lsyl 'anl (bkA n 1)) (list 'Lsyl 'anl (bkA n 7)) (list 'Lsyl 'anr (bkA n 7))
					(list 'Lsyl 'anl (bkA n 8)) (bkA n 9) (bkA n 10))))
		(define (bkP4-JFS n)
			(list 'mpbird
				(list 'noteqd
					(list 'Lsyl 'ordLtCongR
						(list 'Lsyl 'Taddeq2 (list 'Lsyl 'bkS_listLen (list 'Lsyl 'anll (bkP4-JQ n))))))
				(list 'Lsyl 'anlr (bkP4-JQ n))))
		(define (bkP4-JN n U QX lt ph)
			(bkS_nApp 'bkP4_nextJ
				(list (U (list 'Lsyl 'anl (bkA n 1))) (U (bkA n 6)) (U (bkA n 7))
					(U (list 'Lsyl 'anl (bkA n 8))) '(La1i mEqId)
					(U (list 'word_belowNat (list 'Lsyl 'anr (bkA n 8)))) '(La1i mEqId)
					(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bk_sizeJmp (U (bkA n 9))))
						(list 'mpbird (list 'Lsyl 'word_ltCongL QX) lt)) ph)))
		(define (bkP4-JN%m n U QX lt ph)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 1)))
						(lambda (%v34)
							(tac-bind (mm1-call U (bkA n 6))
								(lambda (%v35) (tac-bind (mm1-call U (bkA n 7)) (lambda (%v36) (tac-bind (mm1-call U (list 'Lsyl 'anl (bkA n 8))) (lambda (%v37) (tac-bind (mm1-call U (list 'word_belowNat (list 'Lsyl 'anr (bkA n 8)))) (lambda (%v38) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call U (bkA n 9)) (lambda (%v31) (tac-return (list 'Lsyl 'bk_sizeJmp %v31)))) (lambda (%v32) (tac-return (list 'Lsyl 'ordLtCongR %v32)))) (lambda (%v33) (tac-return (list 'mpbird %v33 (list 'mpbird (list 'Lsyl 'word_ltCongL QX) lt))))) (lambda (%v39) (tac-return (list %v34 %v35 %v36 %v37 '(La1i mEqId) %v38 '(La1i mEqId) %v39 ph))))))))))))))
					(lambda (%v40) (tac-return (bkS_nApp 'bkP4_nextJ %v40))))))
		(define (bkP4-JM n U wo disj)
			(bkS_nApp 'bkP4_mkJ
				(list (U (bkA n 9)) (U (bkA n 10)) (U (bkA n 11)) (U (bkA n 12)) wo (U (bkA n 14)) disj)))
		(define (bkP4-JM%m n U wo disj)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call U (bkA n 9))
						(lambda (%v41)
							(tac-bind (mm1-call U (bkA n 10))
								(lambda (%v42) (tac-bind (mm1-call U (bkA n 11)) (lambda (%v43) (tac-bind (mm1-call U (bkA n 12)) (lambda (%v44) (tac-bind (mm1-call U (bkA n 14)) (lambda (%v45) (tac-return (list %v41 %v42 %v43 %v44 wo %v45 disj))))))))))))
					(lambda (%v46) (tac-return (bkS_nApp 'bkP4_mkJ %v46))))))
		(define (bkP4-JI n path leaf) (bkS_nApp 'bkP4_insJ (list (bkA n 9) (bkP2-or path leaf))))
		(define bkP4-nN '(La1i bkL_lenNat))
		(theorem F bkP4_j0 ((L D class) (c0 tr p r m t k j M T q set) (bound x a S g w s v m0 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_jmp x a -> bk_arg L j M T x (ir_tCode S) -> bk_srcAt L c0 j (bk_node L j M T) g w s -> E. m0 bk_frame L D j M T g m0 -> bk_world L D w m -> ir_look g x v -> q = mz -> bk_frame L D j M T g m -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (i) (bkA 16 i))) (U (lambda (x) (list 'Lsyl x '(Lsyl anl anl))))
						(U2 (lambda (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl))))))
					(let*
						((FSE
								(list 'mtd (bkP4-JFS 16) (list 'exp (list 'bkS_Tsyl3 'wrW_ltAddR '(La1i tu40) (list 'anwl bkP4-nN) 'anr)))))
						(let*
							((XA (bkS_nApp 'bkK_xaLt (list (h 1) (h 10) FSE)))
								(XV (bkS_nApp 'bkP4_argC (list (U (h 16)) (U (h 10)) (U (h 14)) 'anlr))))
							(let*
								((RCX (list 'Lsyl (list 'mEqTrd '(Lsyl anl anr) XV) 'anl)) (WO (U2 (h 13))) (VA '(!! iald t9 (!! iald X9 (exp (exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anlr))) (Lsyl anr anlr))))))) (VB '(!! iald t9 (!! iald X9 (exp (exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anlr))) (mpbid (Lsyl ordLtCongR (Lsyl Teqcom (Lsyl anr anll))) (Lsyl anr anlr)))))))))
								(let* ((Q1 (list 'mEqTrd (list 'Lsyl 'Taddeq1 (U2 (h 15))) '(La1i bkP4_js0)))) (let* ((QZ (list 'mEqTrd Q1 (list 'opsSym (list 'mEqTrd (list 'Lsyl 'bkP4_jsN (list 'anwl bkP4-nN)) '(Lsyl Taddeq1 (Lsyl Tmuleq2 (Lsyl Teqcom anr)))))))) (let* ((POS (bkP4-JN 16 U2 Q1 (list 'bkS_Tsyl3 'bkP4_jqA '(La1i pZeroNat) (list 'anwl bkP4-nN) 'anr) (bkP4-JM 16 U2 WO (list 'Lsyl 'orr (list 'iand RCX (list 'Lsyl 'orl (bkS_nApp 'bkP4_jA (list '(La1i pZeroNat) 'anr (list 'Lsyl 'orl Q1) (U2 (h 16)) VA)))))))) (ZERO (bkP4-JN 16 U2 QZ (list 'bkS_Tsyl3 'bkP4_jqC '(La1i pZeroNat) (list 'anwl bkP4-nN) '(Lsyl orr anr)) (bkP4-JM 16 U2 WO (list 'Lsyl 'orr (list 'iand RCX (list 'Lsyl 'orr (bkS_nApp 'bkP4_jB (list '(La1i pZeroNat) (list 'Lsyl 'ordZeroLeast (list 'anwl bkP4-nN)) (list 'Lsyl 'orl QZ) VB))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23) (bkE 16 (bkS_nApp 'bkK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-JI 16 '(orl orl) (list 'iand (h 15) '(La1i mEqId))) (h 4) (list 'La1i (list 'iani (bkM-nat 1) (bkM-lt 1 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (list 'Lmpd (U (list 'Lsyl 'bkS_TzeroLe bkP4-nN)) (list 'eord (list 'exp ZERO) (list 'exp POS))))))))))))))))))))
		# Argument values: `bk_jarg` is functional, has a witness, moves between binder names; cells below `bk_fs`
		(theorem F bkP4_nthNat ((L J X class)) #"bk_nth L J X -> pNat J"
			'(!! eex l @ !! eex r @ !! eex x @ Lsyl
				(!! eex z @ !! eex j @ mpbid (Lsyl bNatCong anlr) (Lsyl indNatCv (Lsyl bkS_LfoldFin anr)))
				anll))
		(theorem F bkP4_k_bk_jarg_6 ((L D S a class) (g set) (T Xc Yc class))
			#"Xc = Yc -> (bk_jarg L D S a g T Xc <-> bk_jarg L D S a g T Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkLc-cong bkLc-tab 'bk_jarg 6))))
		(theorem F bkP4_jargFun ((L D S a class) (g set) (T X Y class))
			#"bk_jarg L D S a g T X -> bk_jarg L D S a g T Y -> X = Y"
			(mm1-proof
				(let*
					((A (lambda (x) (list 'Lsyl x 'anl))) (B (lambda (x) (list 'Lsyl x 'anr)))
						(nthS '(Lsyl anlr anr)) (eqn '(Lsyl anll anr)))
					(let*
						((YE (list 'sylc 'bkS_nthFun (A 'anll) (B 'anll)))
							(IE
								(bkS_nApp 'bkS_jCan (list (list 'Lsyl 'bkP4_nthNat (A nthS)) (list 'Lsyl 'bkP4_nthNat (B nthS)) (list 'Lsyl 'bkP4_nthNat (A 'anll)) (list 'mEqTrd (A eqn) (list 'opsSym (B eqn)))))))
						(let*
							((PE (list 'sylc 'bkS_nthFun (A nthS) (list 'mpbird (list 'Lsyl 'bkS_LnthCongJ IE) (B nthS))))
								(UE (list 'Lsyl '(bi2i mSetEq) (list 'sylc 'ir_lookFun (A 'anlr) (list 'mpbird (list 'bkS_Tsyl3 'ir_lookCong 'eqidd (list 'Lsyl '(bi1i mSetEq) YE) 'eqidd) (B 'anlr))))))
							(refine
								(list '!! 'eex 'y (list '!! 'eex 'u (list '!! 'eex 'i (list '!! 'eex 'p (list 'Lcom12 (list '!! 'eex 'y2 (list '!! 'eex 'u2 (list '!! 'eex 'i2 (list '!! 'eex 'p2 (list 'Lcom12 (list 'exp (list 'mEqTrd (A '(Lsyl anr anr)) (list 'mEqTrd (list 'mEqTrd (list 'Lsyl 'bkS_fencCong PE) (list 'Lsyl 'bkS_fencCongX UE)) (list 'opsSym (B '(Lsyl anr anr))))))))))))))))))))))
		(theorem F bkP4_jxI ((L D S a class) (g r set) (I class) (y set) (bound X set))
			#"bk_jarg L D S a g I y -> x_reg r x_rax = y -> E. X (bk_jarg L D S a g I X /\ x_reg r x_rax = X)"
			(let* ((XE '(Lsyl (bi2i mSetEq) anl)))
				(list 'exp
					(list '!! 'put 'X
						(list 'exp
							(list 'iand (list 'mpbird (list 'Lsyl 'bkP4_k_bk_jarg_6 XE) '(Lsyl anl anr))
								(list 'mEqTrd '(Lsyl anr anr) (list 'opsSym XE))))))))
		(theorem F bkP4_jxR ((L D S a class) (g r set) (I class) (bound X X8 set))
			#"E. X (bk_jarg L D S a g I X /\ x_reg r x_rax = X) -> E. X8 (bk_jarg L D S a g I X8 /\ x_reg r x_rax = X8)"
			'(!! eex X @ sylc bkP4_jxI anl anr))
		(theorem F bkP4_jca ((L D C class))
			#"bk_ok L D -> pNat C -> paLT C bk_fs -> pNat (bk_ca L C) /\ paLT (bk_ca L C) u80000000"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(bkE 3
					(bkS_nApp 'bkK_caLt
						(list (bkA 3 1) (bkA 3 2)
							(bkS_nApp 'wrW_ltAddR
								(list (bkA 3 2) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) (bkA 3 3))))))))
		(theorem F bkP4_zLt ((I N class)) #"pNat I -> paLT I N -> paLT mz N"
			'(exp @ Lmpd (Lsyl bkS_TzeroLe anl) @ eord (exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl))
				(exp @ bkS_Tsyl3 ordTrans (La1i pZeroNat) anr (Lsyl anr anl))))
		# The copies to the frame cells `en + t`: one more after a store; all of them start the copies to the cells `t`
		(theorem F bkP4_jstA ((L D S a class) (g m m2 set) (E class) (i X0 set) (bound t X set))
			#"bk_src L D -> a64_wr m (bk_ca L (pAdd E i)) X0 m2 -> pNat E -> pNat i -> bk_jarg L D S a g i X0 -> A. t A. X (word_below i t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L (pAdd E t)) X) -> A. t A. X (word_below (ms i) t -> bk_jarg L D S a g t X -> a64_rd m2 (bk_ca L (pAdd E t)) X)"
			(mm1-proof
				(let*
					((h (lambda (k) (list 'Lsyl (bkA 5 k) '(Lsyl anl anll))))
						(L1 (lambda (x) (list 'Lsyl x 'anl))) (P '(Lsyl anr anll)) (WB 'anlr) (JT 'anr))
					(let* ((nt (list 'word_belowNat WB)) (src (h 1)))
						(let*
							((LT (bkS_nApp 'bkS_fkeepLo (list (L1 src) (L1 (h 2)) (L1 (list 'sylc 'pAddNat (h 3) (h 4))) (L1 (list 'sylc 'pAddNat (h 3) nt)) (list 'bkS_Tsyl3 'wrW_ltAddL (L1 nt) (L1 (h 3)) 'anr) (list 'Lmpd (L1 JT) (list 'Lmpd (list 'iand (list 'Lsyl 'anl (L1 WB)) 'anr) (L1 P))))))
								(EQ (list 'mpbird (list 'bkS_frdD (list 'Lsyl 'bkLc_k_bk_ca_1 (list 'Lsyl 'Taddeq2 'anr)) (list 'opsSym (list 'sylc 'bkP4_jargFun (L1 (h 5)) (list 'mpbid (list 'Lsyl 'bkP4_k_bk_jarg_5 'anr) (L1 JT))))) (list 'Lsyl 'bk_wrRd (L1 (h 2))))))
							(refine
								(bkE 5 (list '!! 'alimd 't (list '!! 'alimd 'X (list 'exp (list 'exp (list 'exp (list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc nt (h 4)) (list 'Lsyl 'anr WB)) (list 'eord (list 'exp LT) (list 'exp EQ)))))))))))))))
		(theorem F bkP4_jAB ((L D S a class) (g m set) (E class) (bound t X set))
			#"A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L (pAdd E t)) X) -> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t mz -> a64_rd m (bk_ca L t) X) /\ (~ paLT t mz -> a64_rd m (bk_ca L (pAdd E t)) X))"
			'(!! alimi t @ !! alimi X @ exp @ exp @ iand
				(exp @ sylc absurd (Lsyl ordZeroLeast @ word_belowNat @ Lsyl anlr anl) anr)
				(exp @ Lmpd (Lsyl anr anl) (Lmpd (Lsyl anlr anl) (Lsyl anll anl)))))
		# Phase `2i+1`: load argument `i` into rax
		(theorem F bkP4_j1 ((L D class) (c0 tr p r m t k j M T q set) (bound x a S g w s v m0 i t9 X9 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_jmp x a -> bk_arg L j M T x (ir_tCode S) -> bk_srcAt L c0 j (bk_node L j M T) g w s -> E. m0 bk_frame L D j M T g m0 -> bk_world L D w m -> ir_look g x v -> q = pAdd (pMul u2 i) u1 -> word_below (bk_len a) i -> bk_frame L D j M T g m -> A. t9 A. X9 (word_below i t9 -> bk_jarg L D S a g t9 X9 -> a64_rd m (bk_ca L (pAdd (bk_en L j M T) t9)) X9) -> x_reg r x_rcx = bk_cv L v -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (i) (bkA 19 i))) (U (lambda (x) (list 'Lsyl x '(Lsyl anl anl)))))
					(let*
						((FSE
								(list 'mtd (bkP4-JFS 19) (list 'exp (list 'bkS_Tsyl3 'wrW_ltAddR '(La1i tu40) (list 'anwl bkP4-nN) 'anr))))
							(NI (list 'word_belowNat (h 16))) (ILT (list 'Lsyl 'anr (h 16))))
						(let*
							((XA (bkS_nApp 'bkP4_jXa (list (bkP4-JQ 19) (h 16) (h 1) FSE)))
								(JARG (bkS_nApp 'bkP4_jArgX (list (U (bkP4-JQ 19)) (U (h 16)) (U (h 17)) 'anlr)))
								(RCX (list 'mEqTrd (bkS_nApp 'bkK_movO (list '(La1i tu1) 'anr (list 'La1i (bkM-ne 1 0)))) (U (h 19))))
								(QX (list 'mEqTrd (list 'Lsyl 'Taddeq1 (U (h 15))) (list 'Lsyl 'bkP4_jsA (U (list 'sylc 'pMulNat '(La1i tu2) NI))))))
							(let*
								((PH (bkP4-JM 19 U (U (h 13)) (list 'Lsyl 'orr (list 'iand RCX (list 'Lsyl 'orl (bkS_nApp 'bkP4_jA (list (U NI) (U ILT) (list 'Lsyl 'orr (list 'iand QX (bkS_nApp 'bkP4_jxI (list JARG '(Lsyl anl anr))))) (U (h 17)) (U (h 18))))))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20) (bkE 19 (bkS_nApp 'bkK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-JI 19 '(orl orr) (bkS_nApp 'bkP4_jc (list (h 16) (bkP2-or '(orl orl orl) (list 'iand (h 15) '(La1i mEqId)))))) (h 4) (list 'La1i (list 'iani (bkM-nat 0) (bkM-lt 0 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (bkP4-JN 19 U QX (U (bkS_nApp 'bkP4_jqB (list NI '(La1i bkL_lenNat) ILT))) PH)))))))))))))))
		# Phase `2i+2`: store argument `i` into frame cell `en + i`
		(theorem F bkP4_j2 ((L D class) (c0 tr p r m t k j M T q set) (bound x a S g w s v m0 i t9 X9 X8 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_jmp x a -> bk_arg L j M T x (ir_tCode S) -> bk_srcAt L c0 j (bk_node L j M T) g w s -> E. m0 bk_frame L D j M T g m0 -> bk_world L D w m -> ir_look g x v -> q = pAdd (pMul u2 i) u2 -> word_below (bk_len a) i -> bk_frame L D j M T g m -> A. t9 A. X9 (word_below i t9 -> bk_jarg L D S a g t9 X9 -> a64_rd m (bk_ca L (pAdd (bk_en L j M T) t9)) X9) -> x_reg r x_rcx = bk_cv L v -> E. X8 (bk_jarg L D S a g i X8 /\ x_reg r x_rax = X8) -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (k) (list 'Lsyl (bkA 19 k) 'anl))) (U (lambda (x) (list 'Lsyl x 'anl)))
						(U3 (lambda (x) (sUp 3 x))) (ENN '(La1i bkS_enNat)) (nN '(La1i bkL_lenNat)))
					(let*
						((NI (list 'word_belowNat (h 16))) (ILT (list 'Lsyl 'anr (h 16)))
							(JFS1 (list 'Lsyl (bkP4-JFS 19) 'anl)))
						(let*
							((JC (bkS_nApp 'bkP4_jcell (list ENN nN NI ILT JFS1)))
								(ENI (list 'sylc 'pAddNat ENN NI)))
							(let*
								((CA (bkS_nApp 'bkP4_jca (list (h 1) ENI (list 'Lsyl 'anl JC)))) (INS (bkS_nApp 'bkP4_insJ (list (h 9) (bkP2-or '(orl orr) (bkS_nApp 'bkP4_jc (list (h 16) (bkP2-or '(orl orl orr) (list 'iand (h 15) '(La1i mEqId))))))))) (WR (list 'mpbid (list 'bkM_wrXD (U '(Lsyl anr anr))) 'anr)) (src2 (U (list 'Lsyl 'anl (h 1)))))
								(let* ((FR2 (bkS_nApp 'bkS_frameWr (list src2 WR (U ENI) (U (list 'sylc 'bkS_fnlt ENN NI)) (U (h 17))))) (WO2 (bkS_nApp 'bk_worldWr (list (U (h 1)) (U (h 13)) WR (U ENI) (U (list 'Lsyl 'anl JC))))) (AT2 (bkS_nApp 'bkP4_jstA (list src2 WR (U ENN) (U NI) (U '(Lsyl anl anr)) (U (h 18))))) (RCX2 (U (h 19))) (V (lambda (x) (list 'Lsyl x 'anl)))) (let* ((QXa (list 'mEqTrd (list 'Lsyl 'Taddeq1 (V (U (h 15)))) (list 'Lsyl 'bkP4_jsB (V (U NI))))) (NSI (list 'Lsyl 'pSuccNat (V (U NI))))) (let* ((CLT (bkP4-JN 19 U3 QXa (list 'bkS_Tsyl3 'bkP4_jqA NSI nN 'anr) (bkP4-JM 19 U3 (V WO2) (list 'Lsyl 'orr (list 'iand (V RCX2) (list 'Lsyl 'orl (bkS_nApp 'bkP4_jA (list NSI 'anr (list 'Lsyl 'orl QXa) (V FR2) (V AT2))))))))) (QXb (list 'mEqTrd QXa (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 'anr)) (list 'opsSym (list 'Lsyl 'bkP4_jsN nN)))))) (let* ((CEQ (bkP4-JN 19 U3 QXb (list 'bkS_Tsyl3 'bkP4_jqC '(La1i pZeroNat) nN (list 'Lsyl 'orl (list 'sylc 'bkP4_zLt (V (U NI)) (V (U ILT))))) (bkP4-JM 19 U3 (V WO2) (list 'Lsyl 'orr (list 'iand (V RCX2) (list 'Lsyl 'orr (bkS_nApp 'bkP4_jB (list '(La1i pZeroNat) (list 'Lsyl 'ordZeroLeast nN) (list 'Lsyl 'orl QXb) (list 'Lsyl 'bkP4_jAB (list 'mpbid (list 'Lsyl 'bkP4_jtA 'anr) (V AT2)))))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38) (bkE 19 (list 'Lsyl '(!! bkK_al2ex X8) (list '!! 'iald 'X8 (list 'exp (bkS_nApp 'bkK_st (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) INS (h 4) (list 'La1i (list 'iani (bkM-nat 0) (bkM-lt 0 8))) (list 'Lsyl 'anl CA) (list 'Lsyl 'anr CA) (list 'Lsyl 'bkP2_caNlt ENI) (list '!! 'iald 'm2 (list 'exp (list 'Lmpd (U (list 'sylc 'ordSuccBound NI ILT)) (list 'eord (list 'exp CEQ) (list 'exp CLT))))))))))))))))))))))
		# Copies to the cells `t`: a read value is a set, every argument has a value, instances, one more after a store
		(theorem F bkP4_rdEx ((M A X class) (bound x set)) #"a64_rd M A X -> E. x a64_rd M A x"
			'(!! opsUseNat x2 (Lsyl anl bk_rdWord) @ !! put x @ exp @ mpbird
				(bkS_frdD (La1i mEqId) (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr))) (Lsyl anl anr)))
		(theorem F bkP4_jRd ((L D J M T class) (a S g m set) (bound i x set))
			#"bkS_jQ L J M T a S -> word_below (bk_len a) i -> bk_frame L D J M T g m -> E. x a64_rd m (bk_xa L (bk_en L J M T) (bk_at a i)) x"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(sExps 3
					(bkP4-jI 3
						(list 'Lmpd (sApp 'bkS_jArgF (sUp 2 (sH 3 3)) '(Lsyl anr anr))
							(sElim '(u9)
								(list 'Lsyl 'bkP4_rdEx (list 'mpbird (list 'Lsyl 'bkP4_k_rd1 (list 'Lsyl bkP4-jXE 'anl)) '(Lsyl anrr anr)))))))))
		(theorem F bkP4_jArgE ((L D J M T class) (a S g set) (bound i m0 X set))
			#"bkS_jQ L J M T a S -> word_below (bk_len a) i -> E. m0 bk_frame L D J M T g m0 -> E. X bk_jarg L D S a g i X"
			(mm1-proof
				(let* ((G (lambda (p) (list 'Lsyl p '(Lsyl anl anr)))))
					(refine
						(bkE 2
							(list 'Lsyl '(!! bkK_al2ex m0)
								(list '!! 'iald 'm0 (list 'exp (list 'Lmpd (bkS_nApp 'bkP4_jRd (list 'anll 'anlr 'anr)) (sElim '(x7) (list '!! 'put 'X (list 'exp (list 'mpbird (list 'Lsyl 'bkP4_k_bk_jarg_6 '(Lsyl (bi2i mSetEq) anl)) (bkS_nApp 'bkP4_jArgX (list (G 'anll) (G 'anlr) (G 'anr) '(Lsyl anr anr))))))))))))))))
		(theorem F bkP4_jBat ((L D S a class) (g m set) (E I class) (y Y set) (bound t X set))
			#"A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t I -> a64_rd m (bk_ca L t) X) /\ (~ paLT t I -> a64_rd m (bk_ca L (pAdd E t)) X)) -> word_below (bk_len a) y -> bk_jarg L D S a g y Y -> (paLT y I -> a64_rd m (bk_ca L y) Y) /\ (~ paLT y I -> a64_rd m (bk_ca L (pAdd E y)) Y)"
			(mm1-proof
				(let*
					((teq '(Lsyl anr anll)) (xeq '(Lsyl anl (Lsyl anl anll))) (P '(Lsyl anr (Lsyl anl anll))))
					(let* ((TE (list 'Lsyl '(bi2i mSetEq) teq)) (XE (list 'Lsyl '(bi2i mSetEq) xeq)))
						(let*
							((WT (list 'mpbird (list 'Lsyl 'xBelowIdx teq) 'anlr))
								(JT (list 'mpbird (list 'bitrd (list 'Lsyl 'bkP4_k_bk_jarg_5 TE) (list 'Lsyl 'bkP4_k_bk_jarg_6 XE)) 'anr))
								(CR (list 'aneqd (list 'imeqd (list 'Lsyl 'word_ltCongL TE) (list 'bkS_frdD (list 'Lsyl 'bkLc_k_bk_ca_1 TE) XE)) (list 'imeqd (list 'noteqd (list 'Lsyl 'word_ltCongL TE)) (list 'bkS_frdD (list 'Lsyl 'bkLc_k_bk_ca_1 (list 'Lsyl 'Taddeq2 TE)) XE)))))
							(refine
								(list '!! 'get 't (list 'Lcom12 (list '!! 'get 'X (list 'exp (list 'exp (list 'exp (list 'exp (list 'mpbid CR (list 'Lmpd JT (list 'Lmpd WT P))))))))))))))))
		(theorem F bkP4_ltPlus ((I T E class))
			#"pNat I -> pNat T -> pNat E -> ~ paLT T (ms I) -> paLT I (pAdd E T)"
			(let* ((h (lambda (k) (bkA 4 k))))
				(bkE 4
					(list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Daddcom (h 2) (h 3)))
						(list 'bkS_Tsyl3 'wrW_ltAddR (h 1) (h 3)
							(bkS_nApp 'bkP4_fltLe
								(list (h 1) (list 'Lsyl 'pSuccNat (h 1)) (h 2) (list 'Lsyl 'ordLtSuccSelf (h 1)) (h 4))))))))
		(theorem F bkP4_leN ((A B class)) #"pNat A -> (paLT A B \/ A = B) -> ~ paLT B A"
			(bkE 2
				'(Lmpd anr
					(eord (exp (sylc bkK_asym (Lsyl anl anl) anr))
						(exp
							(mpbird (noteqd (Lsyl word_ltCongL (opsSym anr))) (Lsyl ordIrrefl (Lsyl anl anl))))))))
		(theorem F bkP4_jstB ((L D S a class) (g m m2 set) (E class) (i X0 set) (bound t X set))
			#"bk_src L D -> a64_wr m (bk_ca L i) X0 m2 -> pNat E -> pNat i -> bk_jarg L D S a g i X0 -> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t i -> a64_rd m (bk_ca L t) X) /\ (~ paLT t i -> a64_rd m (bk_ca L (pAdd E t)) X)) -> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t (ms i) -> a64_rd m2 (bk_ca L t) X) /\ (~ paLT t (ms i) -> a64_rd m2 (bk_ca L (pAdd E t)) X))"
			(mm1-proof
				(let*
					((h (lambda (k) (list 'Lsyl (bkA 5 k) '(Lsyl anl anll))))
						(L1 (lambda (x) (list 'Lsyl x 'anl))) (L2 (lambda (x) (sUp 2 x))) (P '(Lsyl anr anll))
						(WB 'anlr) (JT 'anr))
					(let* ((nt (list 'word_belowNat WB)) (RT (list 'Lmpd JT (list 'Lmpd WB P))))
						(let*
							((LO1 (bkS_nApp 'bkS_fkeepLo (list (L2 (h 1)) (L2 (h 2)) (L2 (h 4)) (L2 nt) 'anr (list 'Lmpd 'anr (list 'Lsyl 'anl (L2 RT))))))
								(LO2 (list 'mpbird (list 'bkS_frdD (list 'Lsyl 'bkLc_k_bk_ca_1 'anr) (list 'opsSym (list 'sylc 'bkP4_jargFun (L2 (h 5)) (list 'mpbid (list 'Lsyl 'bkP4_k_bk_jarg_5 'anr) (L2 JT))))) (list 'Lsyl 'bk_wrRd (L2 (h 2)))))
								(NLI (list 'mtd 'anr (list 'exp (list 'mpbird (list 'sylc 'bkS_TltSucc (L2 nt) (L2 (h 4))) '(Lsyl orl anr))))))
							(let*
								((LO (list 'Lmpd (list 'mpbid (list 'sylc 'bkS_TltSucc (L1 nt) (L1 (h 4))) 'anr) (list 'eord (list 'exp LO1) (list 'exp LO2)))) (HI (bkS_nApp 'bkS_fkeepHi (list (L1 (h 1)) (L1 (h 2)) (L1 (h 4)) (L1 (list 'sylc 'pAddNat (h 3) nt)) (bkS_nApp 'bkP4_ltPlus (list (L1 (h 4)) (L1 nt) (L1 (h 3)) 'anr)) (list 'Lmpd NLI (list 'Lsyl 'anr (L1 RT)))))))
								(refine (bkE 5 (list '!! 'alimd 't (list '!! 'alimd 'X (list 'exp (list 'exp (list 'exp (list 'iand (list 'exp LO) (list 'exp HI)))))))))))))))
		(theorem F bkP4_jBA ((L D S a class) (g m set) (E class) (bound t X set))
			#"A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t (bk_len a) -> a64_rd m (bk_ca L t) X) /\ (~ paLT t (bk_len a) -> a64_rd m (bk_ca L (pAdd E t)) X)) -> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L t) X)"
			'(!! alimi t @ !! alimi X @ exp @ exp @ Lmpd (Lsyl anr anlr) @ Lsyl anl @ Lmpd anr
				(Lmpd anlr anll)))
		(theorem F bkP4_jEnt ((L D class) (c0 j M T g w s m x a S v set) (bound m0 t X j2 g2 s2 set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_jmp x a -> bk_arg L j M T x (ir_tCode S) -> bk_srcAt L c0 j (bk_node L j M T) g w s -> bk_world L D w m -> ir_look g x v -> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L t) X) -> E. m0 bk_frame L D j M T g m0 -> E. j2 E. g2 E. s2 ((word_below (bk_nb L) j2 /\ bk_cv L v = bk_addr (bk_idx L j2 mz mz mz)) /\ bk_here L D c0 j2 mz mz g2 w s2 m)"
			(mm1-proof
				(let* ((h (lambda (k) (list 'Lsyl (bkA 10 k) 'anl))))
					(refine
						(bkE 10
							(list 'Lsyl '(!! bkK_al2ex m0)
								(list '!! 'iald 'm0 (list 'exp (bkS_nApp 'bk_enterJmp (list (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) 'anr (h 8) (h 9) (h 10)))))))))))
		# Phase `2(n+i)+1`: load the copy of argument `i` from frame cell `en + i`
		(theorem F bkP4_j3 ((L D class) (c0 tr p r m t k j M T q set) (bound x a S g w s v m0 i t9 X9 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_jmp x a -> bk_arg L j M T x (ir_tCode S) -> bk_srcAt L c0 j (bk_node L j M T) g w s -> E. m0 bk_frame L D j M T g m0 -> bk_world L D w m -> ir_look g x v -> q = pAdd (pMul u2 (pAdd (bk_len a) i)) u1 -> pNat i -> paLT i (bk_len a) -> A. t9 A. X9 (word_below (bk_len a) t9 -> bk_jarg L D S a g t9 X9 -> (paLT t9 i -> a64_rd m (bk_ca L t9) X9) /\ (~ paLT t9 i -> a64_rd m (bk_ca L (pAdd (bk_en L j M T) t9)) X9)) -> x_reg r x_rcx = bk_cv L v -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (k) (bkA 19 k))) (U (lambda (x) (list 'Lsyl x '(Lsyl anl anl))))
						(V (lambda (x) (list 'Lsyl x 'anl))) (ENN '(La1i bkS_enNat)) (nN '(La1i bkL_lenNat)))
					(let*
						((UV (lambda (x) (V (U x)))) (WBI (list 'iand (list 'Lsyl 'bkS_Tfin (h 16)) (h 17))))
						(let*
							((JC (bkS_nApp 'bkP4_jcell (list ENN nN (h 16) (h 17) (bkP4-JFS 19))))
								(ENI (list 'sylc 'pAddNat ENN (h 16))))
							(let*
								((CA (bkS_nApp 'bkP4_jca (list (h 1) ENI (list 'Lsyl 'anl JC)))) (EX (U (bkS_nApp 'bkP4_jArgE (list (bkP4-JQ 19) WBI (h 12))))) (INST (bkS_nApp 'bkP4_jBat (list (UV (h 18)) (UV WBI) 'anr))))
								(let* ((XE (list 'sylc 'bk_rdFun (V 'anlr) (list 'Lmpd (list 'Lsyl 'ordIrrefl (UV (h 16))) (list 'Lsyl 'anr INST))))) (let* ((JARG (list 'mpbird (list 'Lsyl 'bkP4_k_bk_jarg_6 XE) 'anr)) (RCX (list 'mEqTrd (bkS_nApp 'bkK_movO (list '(La1i tu1) (V 'anr) (list 'La1i (bkM-ne 1 0)))) (UV (h 19)))) (QX (list 'mEqTrd (list 'Lsyl 'Taddeq1 (UV (h 15))) (list 'Lsyl 'bkP4_jsA (UV (list 'sylc 'pMulNat '(La1i tu2) (list 'sylc 'pAddNat nN (h 16)))))))) (let* ((PH (bkP4-JM 19 UV (UV (h 13)) (list 'Lsyl 'orr (list 'iand RCX (list 'Lsyl 'orr (bkS_nApp 'bkP4_jB (list (UV (h 16)) (UV (list 'sylc 'bkK_asym (h 16) (h 17))) (list 'Lsyl 'orr (list 'iand (UV (h 17)) (list 'iand QX (bkS_nApp 'bkP4_jxI (list JARG (V '(Lsyl anl anr))))))) (UV (h 18)))))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20) (bkE 19 (bkS_nApp 'bkK_ld (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) (bkP4-JI 19 '(orl orr) (bkS_nApp 'bkP4_jc (list WBI (bkP2-or '(orl orr) (list 'iand (h 15) '(La1i mEqId)))))) (h 4) (list 'La1i (list 'iani (bkM-nat 0) (bkM-lt 0 8))) (list 'Lsyl 'anl CA) (list 'Lsyl 'anr CA) (list '!! 'iald 'r2 (list '!! 'iald 'x2 (list 'exp (list 'exp (list 'Lmpd EX (sElim '(X7) (bkP4-JN 19 UV QX (UV (bkS_nApp 'bkP4_jqD (list (h 16) nN (h 17)))) PH))))))))))))))))))))
		# Phase `2(n+i)+2`: store the copy of argument `i` into frame cell `i`
		(theorem F bkP4_j4 ((L D class) (c0 tr p r m t k j M T q set) (bound x a S g w s v m0 i t9 X9 X8 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_jmp x a -> bk_arg L j M T x (ir_tCode S) -> bk_srcAt L c0 j (bk_node L j M T) g w s -> E. m0 bk_frame L D j M T g m0 -> bk_world L D w m -> ir_look g x v -> q = pAdd (pMul u2 (pAdd (bk_len a) i)) u2 -> pNat i -> paLT i (bk_len a) -> A. t9 A. X9 (word_below (bk_len a) t9 -> bk_jarg L D S a g t9 X9 -> (paLT t9 i -> a64_rd m (bk_ca L t9) X9) /\ (~ paLT t9 i -> a64_rd m (bk_ca L (pAdd (bk_en L j M T) t9)) X9)) -> x_reg r x_rcx = bk_cv L v -> E. X8 (bk_jarg L D S a g i X8 /\ x_reg r x_rax = X8) -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (k) (list 'Lsyl (bkA 19 k) 'anl))) (U (lambda (x) (list 'Lsyl x 'anl)))
						(U2 (lambda (x) (sUp 2 x))) (ENN '(La1i bkS_enNat)) (nN '(La1i bkL_lenNat)))
					(let*
						((WBI (list 'iand (list 'Lsyl 'bkS_Tfin (h 16)) (h 17)))
							(JC
								(bkS_nApp 'bkP4_jcell (list ENN nN (h 16) (h 17) (list 'Lsyl (bkP4-JFS 19) 'anl)))))
						(let*
							((CA (bkS_nApp 'bkP4_jca (list (h 1) (h 16) (list 'Lsyl 'anr JC))))
								(INS (bkS_nApp 'bkP4_insJ (list (h 9) (bkP2-or '(orl orr) (bkS_nApp 'bkP4_jc (list WBI (bkP2-or '(orr) (list 'iand (h 15) '(La1i mEqId)))))))))
								(WR (list 'mpbid (list 'bkM_wrXD (U '(Lsyl anr anr))) 'anr))
								(SB (U (list 'sylc 'ordSuccBound (h 16) (h 17))))
								(NSI (list 'Lsyl 'pSuccNat (U (h 16)))))
							(let*
								((WO2 (bkS_nApp 'bk_worldWr (list (U (h 1)) (U (h 13)) WR (U (h 16)) (U (list 'Lsyl 'anr JC))))) (BT2 (bkS_nApp 'bkP4_jstB (list (U (list 'Lsyl 'anl (h 1))) WR (U ENN) (U (h 16)) (U '(Lsyl anl anr)) (U (h 18))))) (QX (list 'mEqTrd (list 'Lsyl 'Taddeq1 (U (h 15))) (U (list 'sylc 'bkP4_jsC nN (h 16))))) (LE (list 'Lsyl 'orcom SB)))
								(let* ((PH (bkP4-JM 19 U2 WO2 (list 'Lsyl 'orr (list 'iand (U (h 19)) (list 'Lsyl 'orr (bkS_nApp 'bkP4_jB (list NSI (list 'sylc 'bkP4_leN NSI LE) (list 'Lsyl 'orl QX) BT2)))))))) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27) (bkE 19 (list 'Lsyl '(!! bkK_al2ex X8) (list '!! 'iald 'X8 (list 'exp (bkS_nApp 'bkK_st (list (h 1) (h 2) (h 3) (h 5) (h 6) (h 7) (h 8) INS (h 4) (list 'La1i (list 'iani (bkM-nat 0) (bkM-lt 0 8))) (list 'Lsyl 'anl CA) (list 'Lsyl 'anr CA) (list 'Lsyl 'bkP2_caNlt (h 16)) (list '!! 'iald 'm2 (list 'exp (bkP4-JN 19 U2 QX (list 'bkS_Tsyl3 'bkP4_jqC NSI (U nN) LE) PH)))))))))))))))))
		# Phase `4n+1`: `JMP RCX` into the target block
		(theorem F bkP4_j5 ((L D class) (c0 tr p r m t k j M T q set) (bound x a S g w s v m0 i t9 X9 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_jmp x a -> bk_arg L j M T x (ir_tCode S) -> bk_srcAt L c0 j (bk_node L j M T) g w s -> E. m0 bk_frame L D j M T g m0 -> bk_world L D w m -> ir_look g x v -> q = pAdd (pMul u2 (pAdd (bk_len a) i)) u1 -> i = bk_len a -> A. t9 A. X9 (word_below (bk_len a) t9 -> bk_jarg L D S a g t9 X9 -> (paLT t9 i -> a64_rd m (bk_ca L t9) X9) /\ (~ paLT t9 i -> a64_rd m (bk_ca L (pAdd (bk_en L j M T) t9)) X9)) -> x_reg r x_rcx = bk_cv L v -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((h (lambda (k) (bkA 18 k))) (U (lambda (x) (list 'Lsyl x 'anl))) (WJ2 '(Lsyl anll anr)))
					(let*
						((QE
								(list 'mEqTrd (h 15) (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 (list 'Lsyl 'Taddeq2 (h 16)))) '(La1i (ax_mp bkL_lenNat bkP4_jsE)))))
							(AH (list 'Lsyl 'bkP4_jBA (list 'mpbid (list 'Lsyl 'bkP4_jtB (h 16)) (h 17))))
							(NJ2 (list 'word_belowNat WJ2)) (LJ2 (list 'Lsyl 'anr WJ2)))
						(let*
							((ENT (bkS_nApp 'bkP4_jEnt (list (h 1) (list 'Lsyl 'anl (h 7)) (list 'Lsyl 'anr (h 7)) (list 'Lsyl 'anl (h 8)) (h 9) (h 10) (h 11) (h 13) (h 14) AH (h 12))))
								(IB (bkS_nApp 'bk_idxBlock (list (U (list 'Lsyl 'anl (h 1))) NJ2 LJ2))))
							(let*
								((PH (bkS_nApp 'bk_enterPh (list (U (h 1)) NJ2 LJ2 '(La1i pZeroNat) (list 'Lsyl 'anrl IB) '(La1i pZeroNat) (list 'Lsyl 'anrr IB) '(Lsyl anr anr)))))
								(refine (bkE 18 (list 'Lmpd ENT (sElim '(j2 g2 s2) (bkS_nApp 'bkP4_jmp (list (U (h 1)) (U (h 2)) (U (h 3)) (U (h 5)) (U (h 6)) (U (h 7)) (U (h 8)) (U (bkP4-JI 18 '(orr) (list 'iand QE '(La1i mEqId)))) (U (h 4)) (list 'mEqTrd (U (h 18)) '(Lsyl anlr anr)) PH))))))))))))
		# The two copy families: eliminate the index, dispatch on the phase
		(theorem F bkP4_jFA ((L D class) (c0 tr p r m t k j M T q set) (bound x a S g w s v m0 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_jmp x a -> bk_arg L j M T x (ir_tCode S) -> bk_srcAt L c0 j (bk_node L j M T) g w s -> E. m0 bk_frame L D j M T g m0 -> bk_world L D w m -> ir_look g x v -> x_reg r x_rcx = bk_cv L v -> bkP4_fA L D S a g j M T q r m -> bk_next L D c0 tr t"
			(mm1-proof
				(let* ((h (lambda (k) (sUp 2 (bkA 15 k)))) (V (lambda (x) (list 'Lsyl x 'anl))))
					(let*
						((HS (lambda xs (bkP2-cat (map h '(1 2 3 4 5 6 7 8 9 10 11 12 13 14)) xs)))
							(WB '(Lsyl anll anr)) (FR '(Lsyl anrl anr)) (AH '(Lsyl anrr anr)))
						(with-dummies (aux1 aux2 aux3)
							(bkE 15
								(list 'Lsyl '(!! bkK_al2ex i) (list '!! 'iald 'i (list 'exp (list 'Lmpd '(Lsyl anlr anr) (list 'eord (list 'exp (bkS_nApp 'bkP4_j1 (HS 'anr (V WB) (V FR) (V AH) (h 15)))) (list 'exp (bkS_nApp 'bkP4_j2 (HS '(Lsyl anl anr) (V WB) (V FR) (V AH) (h 15) '(Lsyl bkP4_jxR (Lsyl anr anr))))))))))))))))
		(theorem F bkP4_jFB ((L D class) (c0 tr p r m t k j M T q set) (bound x a S g w s v m0 set))
			#"bk_ok L D -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_node L j M T = ir_jmp x a -> bk_arg L j M T x (ir_tCode S) -> bk_srcAt L c0 j (bk_node L j M T) g w s -> E. m0 bk_frame L D j M T g m0 -> bk_world L D w m -> ir_look g x v -> x_reg r x_rcx = bk_cv L v -> bkP4_fB L D S a g j M T q r m -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((h2 (lambda (k) (sUp 2 (bkA 15 k)))) (h3 (lambda (k) (sUp 3 (bkA 15 k))))
						(V2 (lambda (x) (sUp 2 x))))
					(let*
						((HS2 (lambda xs (bkP2-cat (map h2 '(1 2 3 4 5 6 7 8 9 10 11 12 13 14)) xs)))
							(HS3 (lambda xs (bkP2-cat (map h3 '(1 2 3 4 5 6 7 8 9 10 11 12 13 14)) xs)))
							(NI '(Lsyl anl (Lsyl anll anr))) (NLT '(Lsyl anr (Lsyl anll anr)))
							(AH '(Lsyl anr anr)))
						(let*
							((K1 (list 'Lmpd (list 'sylc 'bkS_Ttri '(La1i bkL_lenNat) (list 'Lsyl NI 'anl)) (list 'eord (list 'eord (list 'exp (bkS_nApp 'bkP4_j5 (HS3 '(Lsyl anr anl) 'anr (V2 AH) (h3 15)))) (list 'exp (bkS_nApp 'bkP4_j3 (HS3 '(Lsyl anr anl) (V2 NI) 'anr (V2 AH) (h3 15))))) (list 'exp (list 'sylc 'absurd (V2 NLT) 'anr)))))
								(K2 (bkS_nApp 'bkP4_j4 (HS2 '(Lsyl anl (Lsyl anr anr)) (list 'Lsyl NI 'anl) '(Lsyl anl anr) (list 'Lsyl AH 'anl) (h2 15) '(Lsyl bkP4_jxR (Lsyl anr (Lsyl anr anr)))))))
							(with-dummies (aux1 aux2 aux3)
								(bkE 15 (list 'Lsyl '(!! bkK_al2ex i) (list '!! 'iald 'i (list 'exp (list 'Lmpd '(Lsyl anlr anr) (list 'eord (list 'exp K1) (list 'exp K2)))))))))))))
		# Steps of a jump
		(theorem F pub bk_stepJmp ((L D class) (c0 w tr p r m t k j M T q set))
			#"bk_ok L D -> bk_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> bk_mem L D m -> p = bk_addr k -> k = bk_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q) -> bk_phJmp L D c0 j M T q r m -> bk_next L D c0 tr t"
			(mm1-proof
				(let*
					((base (map (lambda (n) (list 'Lsyl (bkA 9 n) 'anl)) '(1 3 4 5 6 7 8 9)))
						(J6
							'((Lsyl anl (Lsyl anll anr)) (Lsyl anr (Lsyl anll anr))
								(Lsyl anll (Lsyl anlr anr)) (Lsyl anlr (Lsyl anlr anr))
								(Lsyl anr (Lsyl anlr anr)) (Lsyl anrl anr))))
					(let* ((A14 (lambda (d) (map (lambda (x) (list 'Lsyl x d)) (bkP2-cat base J6)))))
						(with-dummies (aux1 aux2 aux3 aux4)
							(bkE 9
								(bkP2-ex '(x a S g w9 s v) (list 'Lmpd '(Lsyl anrr anr) (list 'eord (list 'exp (bkS_nApp 'bkP4_j0 (bkP2-cat (A14 'anl) '((Lsyl anl anr) (Lsyl anr anr))))) (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'exp (bkS_nApp 'bkP4_jFA (bkP2-cat (A14 '(Lsyl anl anl)) '((Lsyl anl (Lsyl anr anl)) anr)))) (list 'exp (bkS_nApp 'bkP4_jFB (bkP2-cat (A14 '(Lsyl anl anl)) '((Lsyl anl (Lsyl anr anl)) anr))))))))))))))))))
