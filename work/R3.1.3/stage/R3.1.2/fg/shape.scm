# Transpiled once from R3.1.3/stage/R3.1.2/fg/shape.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg shape)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fg ty) F) R3.1.3/stage/R3.1.2/fg/ty:)
		(prefix (only (R3.1.3 stage R3.1.2 fg run2) F) R3.1.3/stage/R3.1.2/fg/run2:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw)
		(only (R3.1.3 stage R3.1.2 fg ty) fgt-ccw fgt-der fgt-ne fgt-rule fgt-up))
	(export F fgs-ceq-op fgs-ceq-imm fgs-ceq-rest fgs-bd fgs-term fgs-blk fgs-fc fgs-pos1 fgs-pos2 fgs-pos3 fgs-pos4)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/shape"))
		(import-unit F R3.1.3/stage/R3.1.2/fg/ty:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/run2:F)
		# Code `C` of a judgment derived over functions `F`, locals `L`, results `R`, depth `D`
		(def F local fgs_dc ((F L R D C class) (dummy a g p z set)) wff
			#"E. g E. a E. z E. p fg_der F L R D (ws_jdg g C a z p)")
		# Code `C` derived in some function of `M`
		(def F local fgs_k ((M D C class) (dummy f set)) wff
			#"E. f (fg_fnOf M f /\ fgs_dc (ws_funcs M) (fg_lt f) (ws_results f) D C)")
		(def F local fgs_i0 ((M D X class)) wff #"X = mz \/ fgs_k M D X")
		# Invariant of reachable codes: the roots `mz`, the invocation, `return`, derived codes, and a `br` before such a rest
		(def F local fgs_inv ((M D C class)) wff
			#"C = mz \/ C = fe_cInvoke \/ C = fe_cRet \/ fgs_k M D C \/ (fe_op C = ws_tBr /\ C = ws_pr (ws_fst C) (ws_snd C) /\ fgs_i0 M D (fe_rest C))")
		(theorem F fgs_fst0 () #"ws_fst mz = mz"
			'(ax_mp tru @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
				(La1i @ Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_fstAt))
				(La1i @ absurd mNoBits)))
		(theorem F fgs_snd0 () #"ws_snd mz = mz"
			'(ax_mp tru @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
				(La1i @ Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_sndAt))
				(La1i @ absurd mNoBits)))
		(theorem F fgs_setOr ((X class)) #"fe_set X = X \/ fe_set X = mz"
			'(ax_mp tru @ casesd (La1i @ Lsyl orl ws_ifT) (La1i @ Lsyl orr ws_ifF)))
		(theorem F fgs_prSurj ((C X Y class)) #"C = ws_pr X Y -> C = ws_pr (ws_fst C) (ws_snd C)"
			'(mEqTrd Lid @ sylc ws_prEq (Lsyl Teqcom (mEqTrd (Lsyl ws_fstEq Lid) (La1i ws_fstPr)))
				(Lsyl Teqcom (mEqTrd (Lsyl ws_sndEq Lid) (La1i ws_sndPr)))))
		(theorem F fgs_noBL ((C O class))
			#"fe_op C = O -> ~ O = ws_tBlock -> ~ O = ws_tLoop -> ~ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop)"
			'(exp @ exp @ mpbird (La1i notor) (iand (sylc fgt_neqTr anlr anll) (sylc fgt_neqTr anr anll))))
		(theorem F fgs_dcCong ((F L R D C C2 class)) #"C = C2 -> (fgs_dc F L R D C <-> fgs_dc F L R D C2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fgs_dc F L R D C) 'C))))
		(theorem F fgs_kCong ((M D C C2 class)) #"C = C2 -> (fgs_k M D C <-> fgs_k M D C2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (ws-cw '(fgs_k M D C) 'C))))
		(theorem F fgs_i0Cong ((M D C C2 class)) #"C = C2 -> (fgs_i0 M D C <-> fgs_i0 M D C2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (ws-cw '(fgs_i0 M D C) 'C))))
		(theorem F fgs_invCong ((M D C C2 class)) #"C = C2 -> (fgs_inv M D C <-> fgs_inv M D C2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16) (ws-cw '(fgs_inv M D C) 'C))))
		(theorem F fgs_derCong4 ((F L R D G C A Z P G2 A2 Z2 P2 class))
			#"G = G2 -> A = A2 -> Z = Z2 -> P = P2 -> (fg_der F L R D (ws_jdg G C A Z P) <-> fg_der F L R D (ws_jdg G2 C A2 Z2 P2))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3) (fgt-ccw '(fg_der F L R D (ws_jdg G C A Z P)) '(G A Z P) '(G2 A2 Z2 P2) 4))))
		(theorem F fgs_derSet ((F L R D J class)) #"fg_der F L R D J -> ws_isSet J"
			(fgt-der '(sylc fgt_setEq anrr (La1i (fgt_fstSet ws_setSet)))))
		(theorem F fgs_dcI ((F L R D G C A Z P class))
			#"fg_der F L R D (ws_jdg G C A Z P) -> fgs_dc F L R D C"
			(mm1-proof
				(let*
					((s (lambda (n) (fgt-up n '(Lsyl fgs_derSet Lid))))
						(r3
							(lambda (e)
								(list 'Lsyl 'fgt_prSetR (list 'Lsyl 'fgt_prSetR (list 'Lsyl 'fgt_prSetR e))))))
					(refine
						`(Lmpd (Lsyl fgt_prSetL ,(s 0))
							(!! eximd g
								(exp (Lmpd (Lsyl fgt_prSetL (Lsyl fgt_prSetR (Lsyl fgt_prSetR ,(s 1)))) (!! eximd a (exp (Lmpd (Lsyl fgt_prSetL ,(r3 (s 2))) (!! eximd z (exp (Lmpd (Lsyl fgt_prSetR ,(r3 (s 3))) (!! eximd p (exp (mpbird (Lmpd anr (Lmpd (Lsyl anr anl) (Lmpd (Lsyl anr anll) (Lmpd (Lsyl anr an3l) (La1i fgs_derCong4))))) an4l)))))))))))))))))
		(define fgs-ceq-op
			(lambda (c) `(mEqTrd (Lsyl ws_fstEq (mEqTrd (Lsyl ws_fstEq ,c) (La1i ws_fstPr))) (La1i ws_fstPr))))
		(define fgs-ceq-imm
			(lambda (c) `(mEqTrd (Lsyl ws_sndEq (mEqTrd (Lsyl ws_fstEq ,c) (La1i ws_fstPr))) (La1i ws_sndPr))))
		(define fgs-ceq-rest (lambda (c) `(mEqTrd (Lsyl ws_sndEq ,c) (La1i ws_sndPr))))
		(define (fgs-bd b)
			`(Lsyl fgs_dcI (Lmpd ,b (Lmpd (Lsyl anlr anl) (Lsyl fgt_beforeDer (Lsyl anll anl))))))
		(define (fgs-term c bm o k)
			`(exp
				(iand (orld (orrd (mEqTrd ,(fgs-ceq-rest c) ,bm)))
					(Lsyl absurd
						(Lmpd (sylc fgt_neqTr (La1i ,(fgt-ne k 13)) ,o)
							(Lmpd (sylc fgt_neqTr (La1i ,(fgt-ne k 12)) ,o) (Lsyl fgs_noBL ,(fgs-ceq-op c))))))))
		(define (fgs-blk c b1 b2)
			`(exp
				(iand (orrd (mpbird (Lsyl fgs_dcCong ,(fgs-ceq-rest c)) ,(fgs-bd b2)))
					(a1d (mpbird (Lsyl fgs_dcCong (Lsyl ws_sndEq ,(fgs-ceq-imm c))) ,(fgs-bd b1))))))
		(theorem F fgs_ruleA ((F L R D I G C A Z P O V Bc K U Q H Fl class) (bound t set))
			#"ws_cert F L R t -> fg_capped D t -> ws_rule F L R t I G C A Z P O V Bc K U Q H Fl -> (C = mz \/ fe_rest C = mz \/ fgs_dc F L R D (fe_rest C)) /\ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop -> fgs_dc F L R D (ws_snd (fe_imm C)))"
			(let* ((c5 '(Lsyl an5l anr)) (c3 '(Lsyl an3l anr)) (sn '(Lsyl fgt_simpleNot (Lsyl anllr anr))))
				`(exp
					(exp
						(Lmpd (Lsyl anr anr)
							(eord
								(eord (eord (eord (eord (exp (iand (orld (orld (Lsyl anll anr))) (Lsyl absurd (Lmpd (La1i ,(fgt-ne 0 13)) (Lmpd (La1i ,(fgt-ne 0 12)) (Lsyl fgs_noBL (mEqTrd (Lsyl ws_fstEq (Lsyl ws_fstEq (Lsyl anll anr))) (La1i (mEqTr (ws_fstEq fgs_fst0) fgs_fst0))))))))) ,(fgs-term c5 '(Lsyl anr (Lsyl an4l anr)) '(Lsyl anr (Lsyl an3l anr)) 17)) ,(fgs-term c5 '(Lsyl anr (Lsyl an4l anr)) '(Lsyl anr (Lsyl an3l anr)) 14)) (exp (iand (orrd (mpbird (Lsyl fgs_dcCong ,(fgs-ceq-rest c3)) ,(fgs-bd '(Lsyl anlr anr)))) (Lsyl absurd (Lmpd (Lsyl anr ,sn) (Lmpd (Lsyl anlr ,sn) (Lsyl fgs_noBL ,(fgs-ceq-op c3)))))))) ,(fgs-blk c5 '(Lsyl anr (Lsyl anll anr)) '(Lsyl anlr anr)))
								,(fgs-blk c5 '(Lsyl anr (Lsyl anll anr)) '(Lsyl anlr anr))))))))
		(theorem F fgs_dcSucc ((F L R D C class))
			#"fgs_dc F L R D C -> (C = mz \/ fe_rest C = mz \/ fgs_dc F L R D (fe_rest C)) /\ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop -> fgs_dc F L R D (ws_snd (fe_imm C)))"
			`(!! eex g @ !! eex a @ !! eex z @ !! eex p
				,(fgt-der `(Lmpd ,fgt-rule (Lmpd anlr (Lsyl fgs_ruleA anll))))))
		(theorem F fgs_kSucc ((M D C class))
			#"fgs_k M D C -> fgs_i0 M D (fe_rest C) /\ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop -> fgs_k M D (ws_snd (fe_imm C)))"
			(mm1-proof
				(let* ((s '(Lsyl fgs_dcSucc anr)))
					(refine
						`(!! eex f
							(iand
								(Lmpd (Lsyl anl ,s) (eord (eord (exp (orld (mEqTrd (Lsyl ws_sndEq anr) (La1i fgs_snd0)))) (exp (orld anr))) (exp (orrd (Lsyl (!! iex f) (iand (Lsyl anl anl) anr))))))
								(exp (Lsyl (!! iex f) (iand (Lsyl anl anl) (Lmpd anr (Lsyl anr (Lsyl ,s anl))))))))))))
		(theorem F fgs_factsC ((M D C O class))
			#"fe_rest C = mz -> fe_op C = O -> ~ O = ws_tBlock -> ~ O = ws_tLoop -> fgs_i0 M D (fe_rest C) /\ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop -> fgs_k M D (ws_snd (fe_imm C)))"
			'(exp @ exp @ exp @ iand (Lsyl orl an3l)
				(Lsyl absurd (Lmpd anr @ Lmpd anlr @ Lsyl fgs_noBL anllr))))
		(define (fgs-fc rest op k)
			`(Lmpd (La1i ,(fgt-ne k 13)) (Lmpd (La1i ,(fgt-ne k 12)) (Lmpd ,op (Lsyl fgs_factsC ,rest)))))
		(define fgs-pos1 '(Lsyl orl (Lsyl orl (Lsyl orl orl))))
		(define fgs-pos2 '(Lsyl orl (Lsyl orl (Lsyl orl orr))))
		(define fgs-pos3 '(Lsyl orl (Lsyl orl orr)))
		(define fgs-pos4 '(Lsyl orl orr))
		(theorem F fgs_facts ((M D C class))
			#"fgs_inv M D C -> fgs_i0 M D (fe_rest C) /\ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop -> fgs_k M D (ws_snd (fe_imm C)))"
			(let*
				((r1 '(mEqTrd (Lsyl ws_sndEq Lid) (La1i ws_sndPr)))
					(o1
						'(mEqTrd (Lsyl ws_fstEq (Lsyl ws_fstEq Lid))
							(La1i (mEqTr (ws_fstEq ws_fstPr) ws_fstPr)))))
				`(eori
					(eori
						(eori
							(eori
								,(fgs-fc '(mEqTrd (Lsyl ws_sndEq Lid) (La1i fgs_snd0)) '(mEqTrd (Lsyl ws_fstEq (Lsyl ws_fstEq Lid)) (La1i (mEqTr (ws_fstEq fgs_fst0) fgs_fst0))) 0)
								,(fgs-fc r1 o1 16)) ,(fgs-fc r1 o1 17)) fgs_kSucc)
					(iand anr
						(Lsyl absurd
							(Lmpd (La1i ,(fgt-ne 14 13)) (Lmpd (La1i ,(fgt-ne 14 12)) (Lsyl fgs_noBL anll))))))))
		(theorem F fgs_invSet ((M D X C class)) #"fgs_inv M D X -> C = fe_set X -> fgs_inv M D C"
			`(exp @ Lmpd (La1i fgs_setOr) @ eord
				(exp @ mpbird (Lsyl fgs_invCong (mEqTrd (Lsyl anr anl) anr)) (Lsyl anl anl))
				(exp @ Lsyl ,fgs-pos1 (mEqTrd (Lsyl anr anl) anr))))
		(theorem F fgs_invI0 ((M D X class)) #"fgs_i0 M D X -> fgs_inv M D X"
			`(eori ,fgs-pos1 ,fgs-pos4))
		(theorem F fgs_brI ((M D X Y class)) #"fgs_i0 M D Y -> fgs_inv M D (fe_brCode X Y)"
			'(Lsyl orr
				(iand (iand (La1i (mEqTr (ws_fstEq ws_fstPr) ws_fstPr)) (La1i (fgs_prSurj mEqId)))
					(mpbird (La1i (fgs_i0Cong ws_sndPr)) Lid))))
		(theorem F fgs_invSucc ((M D class) (bound c d set)) #"fgs_inv M D c -> fe_succ c d -> fgs_inv M D d"
			(let* ((f '(Lsyl fgs_facts anll)))
				`(exp
					(Lmpd anr
						(eord
							(eord
								(eord (exp (sylc fgs_invSet (Lsyl fgs_invI0 (Lsyl anl ,f)) anr)) (exp (sylc fgs_invSet (Lsyl ,fgs-pos4 (Lmpd (Lsyl anl anr) (Lsyl anr ,f))) (Lsyl anr anr))))
								(exp (sylc fgs_invSet (Lsyl fgs_brI (Lsyl anl ,f)) (Lsyl anr anr))))
							(exp (sylc fgs_invSet (La1i (fgs_brI (orl mEqId))) (Lsyl anr anr))))))))
		(theorem F fgs_fnOfI ((M class) (bound i f set)) #"bytes_at (ws_funcs M) i f -> fg_fnOf M f"
			'(Lsyl (!! iex i) @ Lmpd (La1i ws_setSet) @ !! eximd g @ exp @ iand
				(mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) anl) anr))
		(theorem F fgs_atNone ((S class) (i set) (bound f set)) #"~ E. f bytes_at S i f -> ws_at S i = mz"
			'(Lsyl (bi2i df_cleq) @ !! iald x @ ibid
				(exp @ sylc absurd anl
					(Lsyl
						(!! eex j @ !! eex c @ Lsyl (! put f c _ _ (bi2d edgeR))
							(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) anll)) anlr))
						(Lsyl (bi1i (!! ws_atAt j c)) anr))) (exp @ Lsyl (absurd mNoBits) anr)))
		(theorem F fgs_bodyInv ((M B D class) (bound i set))
			#"fg_hyp M B D -> fgs_inv M D (ws_body (fe_fn M i))"
			(mm1-proof
				(let*
					((fv
							'(Lmpd (La1i mEqId)
								(sylc ws_atVal (Lsyl fgt_isSeqLen (Lsyl anlr (Lsyl an4l anl))) anr)))
						(der '(Lmpd anr (Lsyl eal (Lsyl eal (Lsyl anr (Lsyl anll anl)))))))
					(with-dummies (aux1 aux2 aux3)
						`(casesd
							(!! opsElim f
								(exp (Lsyl ,fgs-pos4 (Lsyl (!! iex f) (iand (Lsyl fgs_fnOfI anr) (mpbird (Lsyl fgs_dcCong (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq ,fv))))) (Lsyl fgs_dcI ,der)))))))
							(exp
								(mpbird (Lsyl fgs_invCong (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl fgs_atNone anr))))) (La1i (mEqTr (ws_fstEq (mEqTr (ws_sndEq (mEqTr (ws_sndEq fgs_snd0) fgs_snd0)) fgs_snd0)) fgs_fst0)))) (La1i (ax_mp mEqId ,fgs-pos1)))))))))
		(theorem F fgs_invRoot ((M B D class) (bound d set)) #"fg_hyp M B D -> fe_root M d -> fgs_inv M D d"
			`(exp @ Lmpd anr @ eord
				(eord (eord (exp @ Lsyl ,fgs-pos2 anr) (exp @ Lsyl ,fgs-pos1 anr))
					(exp @ Lsyl ,fgs-pos3 anr))
				(!! opsElim i @ exp @ sylc fgs_invSet (Lsyl fgs_bodyInv (Lsyl anl anl)) anr)))
		(theorem F fgs_invShape ((M D C class)) #"fgs_inv M D C -> C = mz \/ C = ws_pr (ws_fst C) (ws_snd C)"
			'(eori
				(eori (eori (eori orl (Lsyl orr fgs_prSurj)) (Lsyl orr fgs_prSurj))
					(!! eex f @ Lsyl
						(!! eex g @ !! eex a @ !! eex z @ !! eex p @ Lsyl
							(eori orl (Lsyl orr (!! eex o @ !! eex i @ !! eex r @ Lsyl fgs_prSurj anl)))
							(Lsyl fg_ctShape fg_ctDer)) anr)) (Lsyl orr anlr)))
		(theorem F fgs_rootIn ((bound d set) (M class) (x set)) #"fe_closed M x -> fe_root M d -> d es. x"
			(with-dummies (aux1) '(Lsyl (!! eal d) anl)))
		(theorem F fgs_succIn ((bound c d set) (M class) (x set))
			#"fe_closed M x -> c es. x -> fe_succ c d -> d es. x"
			'(Lsyl (!! eal d) (Lsyl (!! eal c) anr)))
		(theorem F fgs_closedCong ((M class) (x y set)) #"x =s y -> (fe_closed M x <-> fe_closed M y)"
			'(aneqd (!! aleqd d (imeq2d elemEq2))
				(!! aleqd c (!! aleqd d (imeqd elemEq2 (imeq2d elemEq2))))))
		(theorem F fgs_inst ((M class) (s t set) (bound x set))
			#"A. x (fe_closed M x -> t es. x) -> fe_closed M s -> t es. s"
			'(!! get x (bi1d (imeqd fgs_closedCong elemEq2))))
		(theorem F fgs_shapeCong ((C C2 class))
			#"C = C2 -> (C = mz \/ C = ws_pr (ws_fst C) (ws_snd C) <-> C2 = mz \/ C2 = ws_pr (ws_fst C2) (ws_snd C2))"
			(mm1-proof
				(ws-cw '(or (wceq C mz) (wceq C (ws_pr (ws_fst C) (ws_snd C)))) 'C)))
		# Reachable code lists of a valid module are empty or pairs, so no helper code value is reachable
		(theorem F pub fg_subShape ((M B D C class))
			#"fg_hyp M B D -> C e. fe_sub M -> C = mz \/ C = ws_pr (ws_fst C) (ws_snd C)"
			(mm1-proof
				(let*
					((hyp '(Lsyl anll anll)) (cx '(Lsyl anr anl)) (sep 'anr)
						(sp
							(lambda (v)
								(list '! 'get 'w v '_ '_ '(bi1d (bieqd elemEq (aneqd elemEq (Lsyl fgs_invCong (bi2i mSetEq)))))))))
					(refine
						`(exp
							(Lmpd anr
								(!! opsElim c (exp (Lmpd (Lsyl anr anll) (!! opsElim y (exp (Lmpd (La1i (! separate y s w (fgs_inv M D w))) (!! opsElim s (exp (mpbid (Lsyl fgs_shapeCong (Lsyl anrl anll)) (Lsyl fgs_invShape (Lsyl anr (mpbid (Lsyl ,(sp 'c) ,sep) (Lmpd (iand (!! iald d (exp (mpbird (Lsyl ,(sp 'd) (Lsyl ,sep anl)) (iand (sylc fgs_rootIn (Lsyl ,cx anl) anr) (sylc fgs_invRoot (Lsyl ,hyp anl) anr))))) (!! iald e (!! iald d (exp (exp (mpbird (Lsyl ,(sp 'd) (Lsyl ,sep anll)) (iand (Lmpd anr (Lmpd (Lsyl anl (mpbid (Lsyl ,(sp 'e) (Lsyl ,sep anll)) anlr)) (Lsyl fgs_succIn (Lsyl ,cx anll)))) (sylc fgs_invSucc (Lsyl anr (mpbid (Lsyl ,(sp 'e) (Lsyl ,sep anll)) anlr)) anr)))))))) (Lsyl (!! fgs_inst aux1) (Lsyl (bi1i fev_subAt) (Lsyl anrr anll))))))))))))))))))))))
		(theorem F fgs_out ((M B D X Y class) (h #"X = ir_pair cz Y")) #"fg_hyp M B D -> ~ X e. fe_sub M"
			'(mtd (La1i (notnot1 h)) (syl6 fgr_notPair fg_subShape)))
		(theorem F pub fg_helperOut ((M B D class))
			#"fg_hyp M B D -> ~ fe_aEntry e. fe_sub M /\ ~ fe_aZf e. fe_sub M /\ ~ fe_aCp e. fe_sub M /\ ~ fe_aRet e. fe_sub M"
			'(iand (iand (iand (fgs_out mEqId) (fgs_out mEqId)) (fgs_out mEqId)) (fgs_out mEqId)))
		# Blocks of `fe_prog M`: one per reachable code list, and the helpers
		(theorem F pub fg_blkSub ((M B D C class))
			#"fg_hyp M B D -> C e. fe_sub M -> ws_isSet C /\ fe_blk (fe_prog M) C fe_S0 (fe_tmpl M C)"
			'(exp @ Lmpd (sylc fg_subShape anl anr) (Lsyl fgr_blkSub anr)))
		(theorem F pub fg_blkEntry ((M B D class))
			#"fg_hyp M B D -> fe_blk (fe_prog M) fe_aEntry fe_S0 (ws_if (ws_fits M) fe_tInvoke fe_tTrap)"
			'(Lsyl fgr_blkEntry (Lsyl an3l fg_helperOut)))
		(theorem F pub fg_blkZf ((M B D class)) #"fg_hyp M B D -> fe_blk (fe_prog M) fe_aZf fe_sZf fe_tZf"
			'(Lsyl fgr_blkZf (Lsyl anllr fg_helperOut)))
		(theorem F pub fg_blkCp ((M B D class)) #"fg_hyp M B D -> fe_blk (fe_prog M) fe_aCp fe_sCp fe_tCp"
			'(Lsyl fgr_blkCp (Lsyl anlr fg_helperOut)))
		(theorem F pub fg_blkRet ((M B D class)) #"fg_hyp M B D -> fe_blk (fe_prog M) fe_aRet fe_S0 fe_tHRet"
			'(Lsyl fgr_blkRet (Lsyl anr fg_helperOut)))))
