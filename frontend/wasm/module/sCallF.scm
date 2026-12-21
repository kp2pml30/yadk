# Transpiled once from R3.1.3/fg/sCallF.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCallF)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCallE) F) frontend/wasm/module/sCallE:)
		(rename (only (frontend wasm tactic rules) call-cw) (call-cw ws-cw))
		(only (frontend wasm module run2a) append)
		(only (model yair irTyping) irt-app irt-expn irt-pj irt-up))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/sCallF"))
		(import-unit F frontend/wasm/module/sCallE:F)
		# Specializing and renaming a copy window
		(theorem F fgk_cSpec1 ((bound x set) (y w e j set) (S T Y class))
			#"A. x (word_below Y j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x) -> word_below Y j -> fe_cl w fe_hOS (pAdd S j) y -> fe_cl e fe_hOS (pAdd T j) y"
			(mm1-proof
				(let* ((xy (list 'Lsyl '(bi2i mSetEq) (irt-pj 4 1))))
					(refine
						(list 'get
							(irt-expn 4
								(irt-app 'fgl_sClEq (list 'Lmpd (irt-app 'fgl_sClEq (irt-pj 4 4) '(La1i mEqId) xy) (list 'Lmpd (irt-pj 4 3) (irt-pj 4 2))) '(La1i mEqId) (list 'opsSym xy))))))))
		(theorem F fgk_cSpec ((bound j x set) (a y w e set) (S T Y J class))
			#"A. j A. x (word_below Y j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x) -> a = J -> paLT J Y -> pNat J -> fe_cl w fe_hOS (pAdd S J) y -> fe_cl e fe_hOS (pAdd T J) y"
			(mm1-proof
				(let* ((jJ (list 'mEqTrd (list 'Lsyl '(bi2i mSetEq) (irt-pj 6 1)) (irt-pj 6 3))))
					(refine
						(list 'get
							(irt-expn 6
								(irt-app 'fgl_sClEq (irt-app 'fgk_cSpec1 (irt-pj 6 2) (list 'mpbird (list 'Lsyl 'fer_belowEq jJ) (list 'iand (irt-pj 6 5) (irt-pj 6 4))) (irt-app 'fgl_sClEq (irt-pj 6 6) (list 'Taddeq2d jJ) '(La1i mEqId))) (list 'Taddeq2d (list 'opsSym jJ)) '(La1i mEqId))))))))
		(theorem F fgk_cCbv ((bound j x j2 x2 set) (w e set) (S T N class))
			#"A. j2 A. x2 (word_below N j2 -> fe_cl w fe_hOS (pAdd S j2) x2 -> fe_cl e fe_hOS (pAdd T j2) x2) -> A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x)"
			(list 'iald
				(list 'iald
					(list 'exp
						(list 'exp
							(irt-app 'fgk_cSpec '(Lsyl anl anl) '(La1i mEqId) '(Lsyl anr (Lsyl anr anl)) '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl))) 'anr))))))
		(theorem F fgk_cPhiW ((bound j x set) (w e e2 set) (M B S T N class))
			#"e =s e2 -> (fe_world word_V (fe_prog M) B e /\ fg_same w e T N /\ A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x) <-> fe_world word_V (fe_prog M) B e2 /\ fg_same w e2 T N /\ A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e2 fe_hOS (pAdd T j) x))"
			'(aneqd (aneqd fgk_worldW fgk_sameW2) (aleqd (aleqd (imeq2d (imeq2d fgk_clW))))))
		(theorem F fgk_cpSpec ((bound e j x set) (e2 w set) (M B D X S T N Sp Fp Cp U K class))
			#"A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e T N /\ A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x)) -> fg_rel M B D X (fe_cfg K Sp Fp Cp U e)) -> (fe_world word_V (fe_prog M) B e2 /\ fg_same w e2 T N /\ A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e2 fe_hOS (pAdd T j) x)) -> fg_rel M B D X (fe_cfg K Sp Fp Cp U e2)"
			(list 'get
				(irt-expn 3
					(list 'mpbid
						(list 'Lsyl 'fgc_relCong
							(list 'Lsyl 'fgk_cfgW (list 'Lsyl '(bi2i mSetEq) (irt-pj 3 1))))
						(list 'Lmpd (list 'mpbird (list 'Lsyl 'fgk_cPhiW (irt-pj 3 1)) (irt-pj 3 3))
							(irt-pj 3 2))))))
		# A copied world exists (induction on the count)
		(def F fgk_cw ((M B S T N class) (w set) (dummy e j x set)) wff
			#"E. e (fe_world word_V (fe_prog M) B e /\ fg_same w e T N /\ A. j A. x (word_below N j -> fe_cl w fe_hOS (pAdd S j) x -> fe_cl e fe_hOS (pAdd T j) x))")
		(theorem F fgk_cwN ((M B S T N N2 class) (w set))
			#"N = N2 -> ((ws_w64 (pAdd S N) -> ws_w64 (pAdd T N) -> fgk_cw M B S T N w) <-> (ws_w64 (pAdd S N2) -> ws_w64 (pAdd T N2) -> fgk_cw M B S T N2 w))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (ws-cw '(wi (ws_w64 (pAdd S N)) (wi (ws_w64 (pAdd T N)) (fgk_cw M B S T N w))) 'N))))
		(theorem F fgk_cwBase ((G wff) (M B S T class) (w set) (hw #"G -> fe_world word_V (fe_prog M) B w"))
			#"G -> fgk_cw M B S T mz w"
			'(Lmpd (La1i ax_6) @ !! sem_eexd aux1 @ exp @ Lsyl iex @ iand
				(iand (mpbird (Lsyl fgk_worldW anr) (anwl hw)) (Lsyl fgk_sameEq (Lsyl eqcom anr)))
				(!! iald aux3 (!! iald aux2 (La1i fgk_below0)))))
		(theorem F fgk_cwStep
			((G wff) (M B S T Y class) (w set) (hw #"G -> fe_world word_V (fe_prog M) B w")
				(nS #"G -> pNat S") (nT #"G -> pNat T") (nY #"G -> pNat Y")
				(hP #"G -> ws_w64 (pAdd S Y) -> ws_w64 (pAdd T Y) -> fgk_cw M B S T Y w")
				(h1 #"G -> ws_w64 (pAdd S (ms Y))") (h2 #"G -> ws_w64 (pAdd T (ms Y))"))
			#"G -> fgk_cw M B S T (ms Y) w"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'nSY '(sylc pAddNat nS nY)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'nTY '(sylc pAddNat nT nY)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'wSY '(sylc fgd_w64Pred nSY (mpbid (Lsyl fgc_w64Cong (mEqTrd (DaddS2 nS nY) (opsSym (Lsyl fgd_succ1 nSY)))) h1))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wTY '(sylc fgd_w64Pred nTY (mpbid (Lsyl fgc_w64Cong (mEqTrd (DaddS2 nT nY) (opsSym (Lsyl fgd_succ1 nTY)))) h2))) mm1-refine-value) (lambda (%_) (letrec ((L (lambda (k p) (irt-up k p)))) (let ((UP (L 3 'anr))) (let ((nj '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl))))) (let ((EQ (let* ((jY (list 'mpbid (list 'sylc 'pPeano2 (list 'anwl nj) (L 6 'nY)) 'anr))) (list 'exp (irt-app 'fgl_sClEq (list 'mpbird (list 'Lsyl 'fe_upSame UP) (irt-app 'fe_clFun (irt-app 'fgl_sClEq '(Lsyl anr anl) (list 'Taddeq2d (list 'opsSym jY)) '(La1i mEqId)) (L 4 '(Lsyl anl anr)))) (list 'Taddeq2d jY) '(La1i mEqId)))))) (let ((LT (let* ((ltj (list 'mpbid (list 'sylc 'ordSucc (list 'anwl nj) (L 6 'nY)) 'anr))) (list 'exp (list 'mpbird (list 'sylc 'fe_upOther UP (list 'fgl_sOffNe (L 6 'nT) (list 'anwl nj) (L 6 'nY) ltj)) (irt-app 'fgk_cSpec (L 5 '(Lsyl anr anr)) '(La1i mEqId) ltj (list 'anwl nj) '(Lsyl anr anl))))))) (tac-bind (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (list 'Lmpd '(Lmpd wTY (Lmpd wSY hP)) (list 'sem_eexd (list 'exp (list 'Lmpd (irt-app 'fgk_readOS '(anwl hw) '(anwl wSY)) (list 'sem_eexd (list 'exp (list 'Lmpd (irt-app 'fgd_upEx '(Lsyl (Lsyl an6l (Lsyl anl anl)) (Lsyl anl (Lsyl anll (Lsyl anr anl)))) (L 2 'wTY) '(Lsyl fgc_w64Set (Lsyl anr anr))) (list 'sem_eexd (list 'exp (list 'Lsyl 'iex (list 'iand (list 'iand (irt-app 'fg_worldUp '(Lsyl anll (Lsyl anr (Lsyl anl anl))) 'anr (L 3 'wTY) '(Lsyl fgd_wvOS (Lsyl anr (Lsyl anr anl)))) (irt-app 'fgk_sameStep '(Lsyl anlr (Lsyl anr (Lsyl anl anl))) 'anr (L 3 'nY))) (list 'iald (list 'iald (list 'exp (list 'exp (list 'Lmpd (list 'sylc 'ordSuccBound nj '(Lsyl anr (Lsyl anr anl))) (list 'eord EQ LT)))))))))))))))))) mm1-refine-value)))))))))))))))))
		(theorem F fgk_cwAll
			((G wff) (M B S T N class) (w set) (hw #"G -> fe_world word_V (fe_prog M) B w")
				(nS #"G -> pNat S") (nT #"G -> pNat T"))
			#"G -> pNat N -> ws_w64 (pAdd S N) -> ws_w64 (pAdd T N) -> fgk_cw M B S T N w"
			`(!! interpIndD aux1 aux2 fgk_cwN fgk_cwN fgk_cwN fgk_cwN (a1d (a1d (fgk_cwBase hw)))
				(exp @ exp @ exp @ fgk_cwStep ,(irt-up 4 'hw) ,(irt-up 4 'nS) ,(irt-up 4 'nT)
					(Lsyl anr (Lsyl anl (Lsyl anl anl))) (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl) anr)))
		(theorem F fgk_hasCp ((P V S T N Sp Fp Cp U K class) (a w set))
			#"fe_has P V fe_sCp -> ws_isSet V -> ws_isSet S -> ws_isSet T -> ws_isSet N -> fe_regs Sp Fp Cp U -> ws_isSet K -> a = fe_cfgC V S T N Sp Fp Cp U K w -> yHas (ir_dom P) a"
			(irt-expn 8
				(irt-app 'fe_cfgHas '(La1i fgk_sCpSet) (irt-pj 8 2)
					(list 'sylc 'ir_pairIsSet (irt-pj 8 3)
						(list 'sylc 'ir_pairIsSet (irt-pj 8 4)
							(list 'sylc 'ir_pairIsSet (irt-pj 8 5) (list 'sylc 'fgc_regsSet (irt-pj 8 6) (list 'sylc 'ir_pairIsSet (irt-pj 8 7) '(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet)))))))
					(irt-pj 8 8) (irt-pj 8 1))))
		# Copy done: enter the continuation
		(theorem F fgk_cp0
			((bound s t n sp fp cp u k w e j x set) (G (wff s t n sp fp cp u k w e j x)) (M B D S class)
				(d set) (hy #"G -> fg_hyp M B D") (hd #"G -> d = fe_cfgC fe_aCp s t n sp fp cp u k w")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hrg #"G -> fe_regs sp fp cp u")
				(ws #"G -> ws_w64 s") (wt #"G -> ws_w64 t") (wn #"G -> ws_w64 n")
				(hall
					#"G -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e t n /\ A. j A. x (word_below n j -> fe_cl w fe_hOS (pAdd s j) x -> fe_cl e fe_hOS (pAdd t j) x)) -> fg_rel M B D S (fe_cfg k sp fp cp u e))")
				(hasK #"G -> fe_has (fe_prog M) k fe_S0") (hn0 #"G -> n = mz"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(let*
					((r '(La1i mEqId)) (s '(La1i ws_setSet))
						(rel
							(irt-app 'fgk_cpSpec 'hall
								'(iand (iand hw (La1i (fgk_sameEq eqid))) (Lsyl fgk_cCbv (iald (iald (exp (Lsyl fgk_below0 (mpbid (Lsyl fgk_belowN (anwl hn0)) anr))))))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						(list 'fgc_okGoS
							(irt-app 'fgk_hasCp '(La1i fg_hasCp) '(La1i fgk_aCpSet) '(Lsyl fgc_w64Set ws)
								'(Lsyl fgc_w64Set wt) '(Lsyl fgc_w64Set wn) 'hrg '(La1i ws_setSet) 'hd)
							(irt-app 'fe_rCp0 '(Lsyl fg_blkCp hy) '(La1i fgk_aCpSet)
								(list 'mEqTrd 'hd (irt-app 'fgk_cfgCEq r r 'hn0 r r r r r)) 'ws 'wt 'hrg
								'(La1i ws_setSet) 'hasK) '(sylc fgc_cfgSet (La1i ws_setSet) hrg)
							(irt-app 'fgt_dnCp0 'hy rel 'hd s s s 'hn0 'hrg s)
							(list 'Lsyl 'orl (list 'Lsyl 'orl (list 'Lsyl 'orl rel))))))))
		# Copy under way: one value copied, the rest pending
		(theorem F fgk_cp1
			((bound s t n sp fp cp u k w e j x k1 set) (G (wff s t n sp fp cp u k w e j x k1)) (M B D S class)
				(d set) (hy #"G -> fg_hyp M B D") (isS #"G -> ws_isSet S") (lv #"G -> ws_live S")
				(hd #"G -> d = fe_cfgC fe_aCp s t n sp fp cp u k w")
				(hw #"G -> fe_world word_V (fe_prog M) B w") (hrg #"G -> fe_regs sp fp cp u")
				(ws #"G -> ws_w64 s") (wt #"G -> ws_w64 t") (wn #"G -> ws_w64 n")
				(wsn #"G -> ws_w64 (pAdd s n)") (hle #"G -> ws_le t s")
				(hall
					#"G -> A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e t n /\ A. j A. x (word_below n j -> fe_cl w fe_hOS (pAdd s j) x -> fe_cl e fe_hOS (pAdd t j) x)) -> fg_rel M B D S (fe_cfg k sp fp cp u e))")
				(hasK #"G -> fe_has (fe_prog M) k fe_S0") (hk1 #"G -> finiteNat k1") (hn1 #"G -> n = ms k1"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'nS '(Lsyl anl ws)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'nT '(Lsyl anl wt)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'nN '(Lsyl anl wn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nk1 '(Lsyl indNatCv hk1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'n1 '(La1i (pSuccNat pZeroNat))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nS1 '(sylc pAddNat nS n1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nT1 '(sylc pAddNat nT n1)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wk1 '(fgk_w64Le nk1 (mpbird (sylc ws_leCong (La1i mEqId) hn1) (fgl_leSuc nk1)) wn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'le1n '(mpbird (sylc ws_leCong (La1i mEqId) hn1) (mpbird (sylc ordSucc (La1i pZeroNat) (Lsyl pSuccNat nk1)) (fgc_le0 nk1)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ls1 '(fgc_leAdd nS n1 nN le1n)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'ws1 '(fgk_w64Le nS1 ls1 wsn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'le11 '(fgl_nLeAddR nT nS n1 hle)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wt1 '(fgk_w64Le nT1 (fgl_leTr nT1 nS1 le11 ls1) wsn)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'wsum '(mpbird (Lsyl fgc_w64Cong (mEqTrd (fgk_idxS nS nk1) (Taddeq2d (opsSym hn1)))) wsn)) mm1-refine-value) (lambda (%_) (letrec ((L (lambda (k p) (irt-up k p)))) (let ((UP '(Lsyl anr (Lsyl anl anl)))) (let ((SM '(Lsyl anlr anr))) (let ((CE '(Lsyl anr anr))) (let ((nj '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl))))) (let ((Z0 (let* ((cly (irt-app 'fgl_sClEq '(Lsyl anr anl) (list 'opsSym (list 'mEqTrd '(Taddeq2d anr) (list 'Dadd02 (L 8 'nS)))) '(La1i mEqId)))) (list 'exp (irt-app 'fgl_sClEq (irt-app 'fgk_cellShift (L 4 UP) (L 3 SM) (L 8 'nT) (L 8 'nk1)) (list 'mEqTrd '(Taddeq2d anr) (list 'Dadd02 (L 8 'nT))) (irt-app 'fe_clFun cly (L 7 '(Lsyl anl anr)))))))) (let ((Z1 (let* ((nk2 '(Lsyl indNatCv (Lsyl anl anr))) (jk '(Lsyl anr anr))) (let* ((IS (list 'mEqTrd (list 'fgk_idxS (L 8 'nS) nk2) (list 'Taddeq2d (list 'opsSym jk)))) (LTC (list 'fgl_ltLe (L 8 'nT) (list 'sylc 'pAddNat (L 8 'nS1) nk2) (L 8 'hle) (list 'mpbid (list 'sylc 'ws_leCong (list 'Lsyl 'fgd_succ1 (L 8 'nS)) '(La1i mEqId)) (list 'fgl_leAdd (L 8 'nS1) nk2)))) (ltk (list 'mpbid (list 'sylc 'ordSucc nk2 (L 8 'nk1)) (list 'mpbid (list 'bitrd (list 'Lsyl 'word_ltCongL jk) (list 'Lsyl 'fgc_ltCongR (L 8 'hn1))) '(Lsyl anr (Lsyl anr (Lsyl anl anl))))))) (let* ((cld (list 'mpbird (list 'sylc 'fe_upOther (L 4 UP) (list 'Lsyl '(con3 Teqcom) (list 'fgl_sNe (L 8 'nT) LTC))) (irt-app 'fgl_sClEq '(Lsyl anr anl) IS '(La1i mEqId))))) (list 'exp (irt-app 'fgl_sClEq (irt-app 'fgk_cSpec (L 3 CE) '(La1i mEqId) ltk nk2 cld) (list 'opsSym (list 'mEqTrd (list 'fgk_idxS (L 8 'nT) nk2) (list 'Taddeq2d (list 'opsSym jk)))) '(La1i mEqId)))))))) (let ((COPYW (list 'Lsyl 'fgk_cCbv (list 'iald (list 'iald (list 'exp (list 'exp (list 'Lmpd (list 'Lsyl 'word_splitNat nj) (list 'eord Z0 (list 'sem_eexd Z1)))))))))) (let ((REL (irt-app 'fgk_cpSpec (L 5 'hall) (list 'iand (list 'iand '(Lsyl anll anr) (list 'mpbird (list 'Lsyl 'fgk_sameN (L 5 'hn1)) (irt-app 'fgk_sameShift (list 'anwl UP) SM (L 5 'nT) (L 5 'nk1)))) COPYW)))) (let ((CPY (irt-app 'fgk_cpyI (L 4 'isS) (L 4 'lv) (L 4 '(Lsyl fgc_w64Set ws1)) (L 4 '(Lsyl fgc_w64Set wt1)) '(La1i ws_setSet) '(La1i ws_setSet) '(Lsyl anr anl) (L 4 'hrg) (L 4 'ws1) (L 4 'wt1) (L 4 'wk1) (L 4 'wsum) (L 4 'le11) (list 'iald (list 'exp REL))))) (letrec ((A (lambda (p) (list 'anwl p)))) (let ((rg (lambda (i) (list 'Lsyl 'fgc_w64Set (list 'Lsyl (irt-pj 4 i) (A 'hrg)))))) (tac-bind (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (list 'Lmpd '(sylc fgk_readOS hw ws) (list 'sem_eexd (list 'exp (list 'fgk_okUp (irt-app 'fgk_hasCp '(La1i fg_hasCp) '(La1i fgk_aCpSet) (A '(Lsyl fgc_w64Set ws)) (A '(Lsyl fgc_w64Set wt)) (A '(Lsyl fgc_w64Set wn)) (A 'hrg) '(La1i ws_setSet) (A 'hd)) (irt-app 'fe_rCp1 (A '(Lsyl fg_blkCp hy)) '(La1i fgk_aCpSet) (A 'hd) (A 'ws) (A 'wt) (A 'wn) (A 'hrg) '(La1i ws_setSet) (A 'hasK) (A '(Lsyl anl hw)) (A '(mEqTrd (Lsyl fgd_succ1 nk1) (opsSym hn1))) (A 'wk1) '(Lsyl anl anr) '(Lsyl anr anr) '(La1i mEqId) (A 'ws1) '(La1i mEqId) (A 'wt1) '(La1i fg_hasCp)) (A 'hw) (A 'wt) '(Lsyl anr anr) (irt-app 'fgk_cfgCSet '(La1i fgk_aCpSet) (A '(Lsyl fgc_w64Set ws1)) (A '(Lsyl fgc_w64Set wt1)) '(La1i ws_setSet) (rg 1) (rg 2) (rg 3) (rg 4) '(La1i ws_setSet)) (A (irt-app 'fgt_dnCp1 'hd '(La1i ws_setSet) '(La1i ws_setSet) '(La1i ws_setSet) 'hrg '(La1i ws_setSet) '(Lsyl fgc_w64Set ws1) '(Lsyl fgc_w64Set wt1) 'nk1 'hn1)) (list 'exp (list 'exp (list 'exp (list 'mpbird '(Lsyl fgc_inCong anr) (list 'Lsyl 'orl (list 'Lsyl 'orr CPY))))))))))) mm1-refine-value))))))))))))))))))))))))))))))))))))))))))))
		(theorem F fgk_cpK ((bound s t n sp fp cp u k w e j x set) (M B D S class) (d set))
			#"(fg_hyp M B D /\ (ws_isSet S /\ ws_live S)) /\ (d = fe_cfgC fe_aCp s t n sp fp cp u k w /\ fe_world word_V (fe_prog M) B w /\ fe_regs sp fp cp u /\ ws_w64 s /\ ws_w64 t /\ ws_w64 n /\ ws_w64 (pAdd s n) /\ ws_le t s /\ A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e t n /\ A. j A. x (word_below n j -> fe_cl w fe_hOS (pAdd s j) x -> fe_cl e fe_hOS (pAdd t j) x)) -> fg_rel M B D S (fe_cfg k sp fp cp u e))) -> fg_ok M B D S d"
			(mm1-proof
				(let* ((b (lambda (i) (list 'Lsyl (irt-pj 9 i) 'anr))))
					(let*
						((nS (list 'Lsyl 'anl (b 4))) (nT (list 'Lsyl 'anl (b 5)))
							(nN (list 'Lsyl 'anl (b 6))))
						(let*
							((wtn (list 'fgk_w64Le (list 'sylc 'pAddNat nT nN) (list 'fgl_nLeAddR nT nS nN (b 8)) (b 7))))
							(let*
								((hasK (list 'Lmpd (list 'Lmpd wtn (list 'Lmpd (b 7) (list 'Lmpd nN (list 'fgk_cwAll (b 2) nS nT)))) (list 'sem_eexd (list 'exp (irt-app 'fgk_relCode '(La1i ws_setSet) (list 'anwl (b 3)) (irt-app 'fgk_cpSpec (list 'anwl (b 9)) '(iand (Lsyl anl anr) (Lsyl fgk_cCbv (Lsyl anr anr))))))))) (base (lambda (n) (map (lambda (h) (irt-up n h)) (list '(Lsyl anl anl) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6))))))
								(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (list 'Lmpd (list 'Lsyl 'word_splitNat nN) (list 'eord (list 'exp (cons 'fgk_cp0 (append (base 1) (list (irt-up 1 (b 9)) (irt-up 1 hasK) 'anr)))) (list 'sem_eexd (list 'exp (list 'fgk_cp1 '(Lsyl anl (Lsyl anl anl)) '(Lsyl anl (Lsyl anr (Lsyl anl anl))) '(Lsyl anr (Lsyl anr (Lsyl anl anl))) (irt-up 1 (b 1)) (irt-up 1 (b 2)) (irt-up 1 (b 3)) (irt-up 1 (b 4)) (irt-up 1 (b 5)) (irt-up 1 (b 6)) (irt-up 1 (b 7)) (irt-up 1 (b 8)) (irt-up 1 (b 9)) (irt-up 1 hasK) '(Lsyl anl anr) '(Lsyl anr anr)))))))))))))
		(theorem F pub fg_okCpy ((M B D S class) (d set))
			#"fg_hyp M B D -> fg_cpy M B D S d -> fg_ok M B D S d"
			'(impd @ exp @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @ sem_eexd @
				sem_eexd @ sem_eexd @ exp (!! fgk_cpK aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)))))
