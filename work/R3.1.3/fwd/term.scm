# Copied from R3.4b/bktTerm.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd term)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd store8) F) store8:)
		(prefix (only (R3.1.3 fwd boot) F) boot:)
		(only (model amd64 mem sem) bkM-lt bkM-nat bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sElim sExps sH sUp))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/term"))
		(import-unit F store8:F)
		(import-unit F boot:F)
		(define (tpth b xs) (if (null? xs) b (tpth (list 'Lsyl (car xs) b) (cdr xs))))
		# The context with each conjunct at a path in `ps` replaced by its sibling
		(define (tRep ps)
			(let* ((lt (map cdr (filter (lambda (q) (eq? (car q) 'l)) ps)))
					(rt (map cdr (filter (lambda (q) (eq? (car q) 'r)) ps)))
					(lp (if (null? lt) 'anl `(Lsyl ,(tRep (filter pair? lt)) anl)))
					(rp (if (null? rt) 'anr `(Lsyl ,(tRep (filter pair? rt)) anr))))
				`(iand ,(if (member '() lt) rp lp) ,(if (member '() rt) lp rp))))
		# `sElim` where the context still holds the eliminated existentials at the paths `ps`
		(define (sElimR ps xs h) `(syl ,(sElim xs h) ,(tRep ps)))
		# The hypothesis at a later slot, from the one of the inner induction
		(theorem F p4t_qAll ((L D class) (c0 set) (Y class) (p r tr set) (K class) (k3 set) (bound k2 set))
			#"A. k2 (paLT K k2 -> p4t_q L D c0 Y p r tr k2) -> paLT K k3 -> p4t_q L D c0 Y p r tr k3"
			'(Lcom12 @ !! sem_getd k2 @ exp @ exp @ mpbid (Lsyl p4t_qCong (Lsyl (bi2i mSetEq) anll)) @ Lmpd
				(mpbird (Lsyl ordLtCongR (Lsyl (bi2i mSetEq) anll)) anlr) anr))
		(theorem F p4t_ihLt ((L D class) (c0 set) (Y class) (p r tr set) (K K2 class) (bound k2 k3 set))
			#"A. k2 (paLT K k2 -> p4t_q L D c0 Y p r tr k2) -> pNat K2 -> paLT K K2 -> p4t_q L D c0 Y p r tr K2"
			(sExps 3
				`(!! opsUseNat k3 ,(sH 3 2)
					(mpbid (Lsyl p4t_qCong (Lsyl anr anr))
						,(sApp 'p4t_qAll `(Lsyl ,(sH 3 1) anl) `(mpbird (Lsyl ordLtCongR (Lsyl anr anr)) (Lsyl ,(sH 3 3) anl)))))))
		(theorem F p4t_ltPlus ((X Q class)) #"pNat X -> pNat Q -> paLT mz Q -> paLT X (pAdd X Q)"
			(sExps 3
				`(mpbid (bitrd (Lsyl word_ltCongL (Dadd01 ,(sH 3 1))) (Lsyl ordLtCongR (Daddcom ,(sH 3 2) ,(sH 3 1))))
					,(sApp 'bkP4_ltAddR '(La1i pZeroNat) (sH 3 1) (sH 3 3)))))
		(define (tnI q) `(sylc pAddNat (La1i p4cL_bsNat) (sylc pAddNat (La1i bkS_sumNat) (sylc pAddNat (La1i bkS_sumNat) ,q))))
		# Phase `Q > 0` of a node lies after its phase 0
		(theorem F p4t_ihQ ((L D class) (c0 set) (Y class) (p r tr j M T set) (Q class) (bound k2 set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> pNat Q -> paLT mz Q -> A. k2 (paLT (p4c_idx L j M T mz) k2 -> p4t_q L D c0 Y p r tr k2) -> p4t_q L D c0 Y p r tr (p4c_idx L j M T Q)"
			(let* ((h (lambda (i) (sH 7 i)))
					(EQ `(mEqTrd (Lsyl p4cLc_k_idx_4 (opsSym (Dadd01 ,(h 5)))) ,(sApp 'p4c_idxPlus (h 1) (h 2) (h 3) (h 4) '(La1i pZeroNat) (h 5))))
					(LT `(mpbird (Lsyl ordLtCongR ,EQ) ,(sApp 'p4t_ltPlus (tnI '(La1i pZeroNat)) (h 5) (h 6)))))
				(with-dummies (aux1) (sExps 7 (sApp 'p4t_ihLt (h 7) (tnI (h 5)) LT)))))
		# The else arm of a spine branch lies after the branch node
		(theorem F p4t_elseLt ((L D class) (j M set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> bk_isBr (bk_node L j M mz) -> p4c_size L j M mz = Tb0 (Tb1 u1) -> paLT (p4c_idx L j M mz mz) (p4c_idx L j (ms M) mz mz)"
			(let* ((h (lambda (i) (sH 5 i))) (SN '(La1i bkS_sumNat)) (Z0 '(La1i pZeroNat))
					(IB (sApp 'p4c_idxBr (h 1) (h 2) (h 3) (h 4)))
					(nM `(word_belowNat ,(h 3)))
					(GL (sApp 'p4t_ltNat '(La1i tu1) `(Lsyl anl ,IB)))
					(L0 `(bkS_Tsyl3 ordTrans ,Z0 (La1i ,(bkM-lt 0 1)) (Lsyl anl ,IB)))
					(SZ0 `(mpbird (Lsyl ordLtCongR (mEqTrd (La1i (p4cL_szAt pZeroNat)) ,(h 5))) (La1i ,(bkM-lt 0 6))))
					(SUMLT (sApp 'bkS_sumLt GL '(La1i p4cL_szH) Z0 L0 Z0 SZ0))
					(nsZ `(mEqTrd (La1i (Taddeq1 bkS_sumZero)) (Dadd02 ,Z0)))
					(POS `(mpbid (Lsyl word_ltCongL ,nsZ) ,SUMLT))
					(EQI `(mEqTrd (Taddeq2d (Taddeq2d ,nsZ)) (Taddeq2d (Dadd02 ,SN))))
					(GSS `(mEqTrd (Lsyl bkS_sumSucc ,nM) (Taddeq2d (Lsyl p4cL_gszAt ,nM))))
					(EQ2 `(mEqTrd ,EQI (Taddeq2d ,GSS)))
					(BS '(La1i p4cL_bsNat))
					(LT2 (sApp 'bkP4_ltAddR SN BS (sApp 'p4t_ltPlus SN SN POS))))
				(with-dummies (aux1)
					(sExps 5
						`(mpbid
							(bitrd (Lsyl word_ltCongL (mEqTrd (Daddcom ,SN ,BS) (opsSym ,EQI)))
								(Lsyl ordLtCongR (mEqTrd (Daddcom (sylc pAddNat ,SN ,SN) ,BS) (opsSym ,EQ2))))
							,LT2)))))
		(theorem F p4t_ihEq ((L D class) (c0 set) (Y class) (p r tr set) (K K2 class) (bound k2 set))
			#"K = K2 -> (A. k2 (paLT K k2 -> p4t_q L D c0 Y p r tr k2) <-> A. k2 (paLT K2 k2 -> p4t_q L D c0 Y p r tr k2))"
			'(!! aleqd k2 @ imeq1d @ Lsyl word_ltCongL Lid))
		(theorem F p4t_un3 ((f set)) #"(f = ir_fShr32 \/ f = ir_fShl32) \/ f = ir_fTrunc8 -> p4c_unary f" '(eori (Lsyl orl orl) orr))
		(theorem F p4t_unZ ((f set)) #"f = ir_fZext8 -> p4c_unary f" '(Lsyl orl orr))
		# The facts at the first slot of a node
		(def F local p4t_fr ((L D class) (c0 set) (Y class) (p r tr j M T g w s b m c o set)) wff
			#"((p4c_ok L D /\ p4t_range L D c0) /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ word_below (bk_gl L j M) T)) /\ (((p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m /\ p4c_mem L D m) /\ p4c_here L D c0 j M T g w s m) /\ ((p4t_ready (bk_prog L) c s /\ yReach (bk_mach L) c0 c) /\ ir_out word_V (bk_prog L) s o))")
		(define (tF p k)
			(tpth p
				(cond ((eq? k 'ok) '(anl anl anl)) ((eq? k 'range) '(anl anl anr)) ((eq? k 'nb) '(anl anr anl anl))
					((eq? k 'M) '(anl anr anl anr)) ((eq? k 'T) '(anl anr anr)) ((eq? k 'seen) '(anr anl anl anl))
					((eq? k 'mem) '(anr anl anl anr)) ((eq? k 'here) '(anr anl anr)) ((eq? k 'ready) '(anr anr anl anl))
					((eq? k 'reach) '(anr anr anl anr)) (else '(anr anr anr)))))
		(define (tP d) (sUp d (sH 3 1)))
		(define (tIH d) (sUp d (sH 3 2)))
		(define (tsrc p) `(Lsyl anl ,(tF p 'ok)))
		(define (tq d n) (sApp 'p4t_ihQ (tsrc (tP d)) (tF (tP d) 'nb) (tF (tP d) 'M) (tF (tP d) 'T) `(La1i ,(bkM-nat n)) `(La1i ,(bkM-lt 0 n)) (tIH d)))
		(define (tstep th p mid post)
			(apply sApp (append (list th) (map (lambda (k) (tF p k)) '(ok nb M T seen mem here)) mid (map (lambda (k) (tF p k)) '(out ready reach)) post)))
		(define (tN d) `(Lsyl anl ,(sUp (- d 1) 'anr)))
		(define (tN2 d a) `(mEqTrd ,(tN d) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq ,a (La1i mEqId))))))
		(theorem F p4t_dOp0 ((L D class) (c0 set) (Y class) (p r set) (bound tr j M T g w s b m c o k2 set))
			#"p4t_fr L D c0 Y p r tr j M T g w s b m c o -> A. k2 (paLT (p4c_idx L j M T mz) k2 -> p4t_q L D c0 Y p r tr k2) -> p4c_op0 L D j M T -> p4t_goal L D c0 Y p r tr o"
			(let* ((K1 (sElimR '((r r r)) '(l) (tstep 'p4t_stepC1 (tP 2) (list (tN 2) '(Lsyl anl (Lsyl anl anr)) '(Lsyl anr (Lsyl anl anr)) '(Lsyl anr anr)) (list (tq 2 2)))))
					(K2 (sElimR '((r r r)) '(l) (tstep 'p4t_stepC64 (tP 2) (list (tN 2) '(Lsyl anl (Lsyl anl anr)) '(Lsyl anr (Lsyl anl anr)) '(Lsyl anr anr)) (list (tq 2 2)))))
					(BIN (lambda (th n) `(exp ,(tstep th (tP 4) (list (tN2 4 '(Lsyl anl (Lsyl anr anl))) 'anr) (list (tq 4 n))))))
					(K3 `(exp (Lmpd (Lsyl anr anr)
						,(sElimR '((l r r r) (r r)) '(x y) `(Lmpd (Lsyl anl (Lsyl anr anl))
							(eord (eord (eord ,(BIN 'p4t_stepEq 7) ,(BIN 'p4t_stepAdd 4)) ,(BIN 'p4t_stepSub 4)) ,(BIN 'p4t_stepLt 14)))))))
					(PARTS '(Lsyl bkS_fblockParts (Lsyl anr anr)))
					(BLK `(Lsyl (!! iex b9)
						(mpbid (Lsyl irt_elCong (sylc ir_pairEq (Lsyl anl ,PARTS) (sylc ir_pairEq (Lsyl anl (Lsyl anr ,PARTS)) (Lsyl anr (Lsyl anr ,PARTS)))))
							,(sApp 'p4cS_fblockIn (tsrc (tP 3)) '(Lsyl anl anr)))))
					(K4 (sElimR '((r r r)) '(v q)
						`(Lmpd (Lsyl anr anr)
							,(sElimR '((r r)) '(j9 b9)
								(tstep 'p4t_stepAddr (tP 3) (list (tN 3) '(Lsyl anl (Lsyl anl (Lsyl anr anl))) '(Lsyl anr (Lsyl anl (Lsyl anr anl))) BLK) (list (tq 3 2)))))))
					(K5 (sElimR '((r r r)) '(h9 e9) (tstep 'p4t_stepTab (tP 2) (list (tN 2) '(Lsyl anl (Lsyl anl anr)) '(Lsyl anr (Lsyl anl anr))) (list (tq 2 2)))))
					(K6 (sElimR '((r r r)) '(e9)
						`(Lmpd (Lsyl anr anr)
							,(sElimR '((r r)) '(x y)
								(tstep 'p4t_stepGet (tP 3) (list (tN 3) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr)) (list (tF (tP 3) 'range) (tq 3 9))))))))
				(with-dummies (aux1)
					(sExps 3
						`(Lmpd ,(sH 3 3)
							,(sElim '(f a k) `(Lmpd (Lsyl anr (Lsyl anr anr)) (eord (eord (eord (eord (eord ,K1 ,K2) ,K3) ,K4) ,K5) ,K6))))))))
		(theorem F p4t_dEff0 ((L D class) (c0 set) (Y class) (p r set) (bound tr j M T g w s b m c o k2 set))
			#"p4t_fr L D c0 Y p r tr j M T g w s b m c o -> A. k2 (paLT (p4c_idx L j M T mz) k2 -> p4t_q L D c0 Y p r tr k2) -> p4c_eff0 L j M T -> p4t_goal L D c0 Y p r tr o"
			(with-dummies ()
				(sExps 3
					`(Lmpd ,(sH 3 3)
						,(sElim '(f a k)
							`(Lmpd (Lsyl anr anr)
								,(sElimR '((r r)) '(e9)
									`(Lmpd (Lsyl anr anr)
										,(sElimR '((r r)) '(x y z)
											(tstep 'p4t_stepSet (tP 3) (list (tN 3) '(Lsyl anl (Lsyl anr anl)) '(Lsyl anl anr))
												(list (tF (tP 3) 'range) (tq 3 9))))))))))))
		(theorem F p4t_dOp1 ((L D class) (c0 set) (Y class) (p r set) (bound tr j M T g w s b m c o k2 set))
			#"p4t_fr L D c0 Y p r tr j M T g w s b m c o -> A. k2 (paLT (p4c_idx L j M T mz) k2 -> p4t_q L D c0 Y p r tr k2) -> p4c_op1 L D j M T -> p4t_goal L D c0 Y p r tr o"
			(let* ((K1 (sElimR '((r r r)) '(h9) (tstep 'p4t_stepMem (tP 2) (list (tN 2) '(Lsyl anl (Lsyl anl anr)) '(Lsyl anr (Lsyl anl anr))) (list (tq 2 2)))))
					(UN (lambda (U)
						`(exp (Lmpd (Lsyl anr anr)
							,(sElimR '((l r r r) (r r)) '(x) (tstep 'p4t_stepUn (tP 3) (list (tN2 3 '(Lsyl anl anr)) `(Lsyl ,U (Lsyl anl (Lsyl anr anl)))) (list (tq 3 3))))))))
					(K4 `(exp (Lmpd (Lsyl anr anr)
						,(sElimR '((l r r r) (r r)) '(x y)
							`(Lmpd (Lsyl anl (Lsyl anr anr))
								,(sElimR '((r r l)) '(i9)
									(tstep 'p4t_stepL8 (tP 4) (list (tN 4) '(Lsyl anl (Lsyl anr (Lsyl anl anl))) '(Lsyl anl (Lsyl anr anl)) 'anr
										'(Lsyl anr (Lsyl anr (Lsyl anr anl))))
										(list (tq 4 18))))))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
					(sExps 3
						`(Lmpd ,(sH 3 3)
							,(sElim '(f a k) `(Lmpd (Lsyl anr (Lsyl anr anr)) (eord (eord (eord ,K1 ,(UN 'p4t_un3)) ,(UN 'p4t_unZ)) ,K4))))))))
		(theorem F p4t_dEff1 ((L D class) (c0 set) (Y class) (p r set) (bound tr j M T g w s b m c o k2 set))
			#"p4t_fr L D c0 Y p r tr j M T g w s b m c o -> A. k2 (paLT (p4c_idx L j M T mz) k2 -> p4t_q L D c0 Y p r tr k2) -> p4c_eff1 L D j M T -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
				(sExps 3
					`(Lmpd ,(sH 3 3)
						,(sElim '(f a k)
							`(Lmpd (Lsyl anr (Lsyl anr anr))
								,(sElimR '((r r r)) '(x y z)
									`(Lmpd (Lsyl anl (Lsyl anr anr))
										,(sElimR '((r r l)) '(i9)
											(tstep 'p4t_stepSt (tP 3) (list (tN 3) '(Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl anl)))) '(Lsyl anl (Lsyl anr anl)) 'anr)
												(list (tq 3 18))))))))))))
		(theorem F p4t_dBr ((L D class) (c0 set) (Y class) (p r set) (bound tr j M T g w s b m c o k2 set) (bound x b9 c9 set))
			#"p4t_fr L D c0 Y p r tr j M T g w s b m c o -> A. k2 (paLT (p4c_idx L j M T mz) k2 -> p4t_q L D c0 Y p r tr k2) -> T = mz /\ E. x E. b9 E. c9 (bk_node L j M T = ir_br x b9 c9 /\ p4c_arg L j M T x (ir_tWord ir_w1)) -> p4t_goal L D c0 Y p r tr o"
			(let* ((P (tP 1)) (TZ (sUp 1 `(Lsyl anl ,(sH 3 3)))) (NB '(Lsyl anl anr))
					(SZ (sApp 'p4c_sizeBr NB))
					(EQ `(mEqTrd (Lsyl p4cLc_k_idx_4 (opsSym ,SZ))
						(mEqTrd (Lsyl p4cL_nextT (word_belowNat ,(tF P 'T)))
							(Lsyl p4cLc_k_idx_3 (mEqTrd (Lsyl Tsuceq ,TZ) (La1i ,(bkM-suc 0)))))))
					(THEN `(mpbid (Lsyl p4t_qCong ,EQ) ,(tq 1 6)))
					(NB0 `(mEqTrd (Lsyl bkS_fnodeCongT (opsSym ,TZ)) ,NB))
					(LT `(mpbird (Lsyl word_ltCongL (Lsyl p4cLc_k_idx_3 ,TZ))
						,(sApp 'p4t_elseLt (tsrc P) (tF P 'nb) (tF P 'M) `(Lsyl bkL_isBrI ,NB0) (sApp 'p4c_sizeBr NB0))))
					(ELSE (sApp 'p4t_ihLt (tIH 1) (tnI '(La1i pZeroNat)) LT)))
				(with-dummies (aux1)
					(sExps 3 `(Lmpd (Lsyl anr ,(sH 3 3)) ,(sElimR '((r r)) '(x b9 c9) (tstep 'p4t_stepBr P (list NB) (list THEN ELSE))))))))
		(theorem F p4t_dEnd ((L D class) (c0 set) (Y class) (p r set) (bound tr j M T g w s b m c o k2 set))
			#"p4t_fr L D c0 Y p r tr j M T g w s b m c o -> A. k2 (paLT (p4c_idx L j M T mz) k2 -> p4t_q L D c0 Y p r tr k2) -> p4c_endOk L j M T -> p4t_goal L D c0 Y p r tr o"
			(let ((one (lambda (th)
						(apply sApp (append (list th) (map (lambda (k) (tF (tP 1) k)) '(ok nb M T seen mem here)) (list '(Lsyl anl anr) (tF (tP 1) 'out)))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5)
					(sExps 3 `(Lmpd ,(sH 3 3) (eord ,(sElim '(x) (one 'p4t_stepExit)) ,(sElim '(x a) (one 'p4t_stepJmp))))))))
		# The step of one node position, by its kind
		(theorem F p4t_nodeStep ((L D class) (c0 set) (Y class) (p r set) (bound tr j M T g w s b m c o k2 set))
			#"p4t_fr L D c0 Y p r tr j M T g w s b m c o -> A. k2 (paLT (p4c_idx L j M T mz) k2 -> p4t_q L D c0 Y p r tr k2) -> p4t_goal L D c0 Y p r tr o"
			(let* ((G (lambda (th) `(exp ,(sApp th '(Lsyl anl (Lsyl anl anl)) '(Lsyl anr (Lsyl anl anl)) 'anr)))))
				(with-dummies (aux1 aux2 aux3)
					(sExps 2
						`(Lmpd ,(sApp 'p4c_kind (tsrc 'anl) (tF 'anl 'nb) (tF 'anl 'M) (tF 'anl 'T))
							(eord
								(eord
									(exp (Lmpd (Lsyl anl anr) (eord (eord ,(G 'p4t_dOp0) ,(G 'p4t_dEff0)) (eord ,(G 'p4t_dOp1) ,(G 'p4t_dEff1)))))
									(exp ,(sApp 'p4t_dBr '(Lsyl anl anl) '(Lsyl anr anl) 'anr)))
								(exp ,(sApp 'p4t_dEnd '(Lsyl anl anl) '(Lsyl anr anl) '(Lsyl anl anr)))))))))
		# The `step` obligation of `p4t_termOf`
		(theorem F p4t_stepAll ((L D Y class) (c0 w p r set) (bound tr o k k2 c s set))
			#"p4t_pre L D Y c0 w p -> yReach (bk_mach L) c0 c -> p4t_node L D c0 Y p r tr c s k -> ir_out word_V (bk_prog L) s o -> A. k2 (paLT k k2 -> p4t_q L D c0 Y p r tr k2) -> p4t_goal L D c0 Y p r tr o"
			(let* ((h (lambda (i) (sUp 1 (sH 5 i))))
					(N (lambda (xs) (tpth 'anr xs)))
					(KEQ (N '(anl anr anl)))
					(OK `(Lsyl anl (Lsyl (bi1i p4c_okIff) (Lsyl anl (Lsyl anl (Lsyl anl ,(h 1)))))))
					(SEEN `(mpbid (Lsyl p4t_seenCongP (Lsyl bkL_addrCong ,KEQ)) ,(N '(anr anl))))
					(IH `(mpbid (Lsyl p4t_ihEq ,KEQ) ,(h 5)))
					(FR `(iand
						(iand (iand ,OK (Lsyl anr ,(h 1))) (iand (iand ,(N '(anl anl anl anl)) ,(N '(anl anl anl anr))) ,(N '(anl anl anr))))
						(iand (iand (iand ,SEEN ,(N '(anr anr anl anl))) ,(N '(anr anr anl anr)))
							(iand (iand ,(N '(anr anr anr)) ,(h 2)) ,(h 4))))))
				(with-dummies ()
					(sExps 5 `(Lmpd ,(sH 5 3) ,(sElim '(j M T g w2 b m) (sApp 'p4t_nodeStep FR IH)))))))
		(theorem F pub p4t_term ((L D Y class) (c0 w p r bit set))
			#"p4c_compile L D = bk_okv Y -> p4c_init L D c0 w -> a64_start Y p -> p4t_range L D c0 -> bk_exits L c0 bit -> (bit = mz \/ bit = u1) -> p4t_nativeExit Y p r bit"
			'(!! p4t_termOf tr o k k2 c s p4t_stepAll))))
