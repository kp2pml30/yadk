# Transpiled once from R2.2-zf.3/sound/branch.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended sound branch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended sound calls) F) model/wasm/extended/sound/calls:)
		(only (model wasm extended sound help) ws-cc ws-cw)
		(only (model wasm extended run step) ws-nat)
		(only (model wasm extended validation validation) ws-ccw ws-proj))
	(export F ws-bh-g ws-bh-guest ws-bh-lbl ws-bh-hd ws-bh-c ws-bh-p ws-bh-o ws-bh-exps ws-bh-l ws-bh-appR ws-bh-app ws-bh-up)
	(begin
		(define F (unit "model/wasm/extended/sound/branch"))
		(import-unit F model/wasm/extended/sound/calls:F)
		(theorem F ws_bhStyCong ((M Root S T class)) #"S = T -> (ws_sty M Root S <-> ws_sty M Root T)"
			(mm1-proof (ws-cw '(ws_sty M Root S) 'S)))
		(theorem F ws_bhStkCong ((A B K class)) #"A = B -> (ws_stk A K <-> ws_stk B K)"
			(mm1-proof (ws-cw '(ws_stk A K) 'A)))
		(theorem F ws_bhMemSet ((C K V L F U Mem class)) #"ws_isSet (ws_run C K V L F U Mem) -> ws_isSet Mem"
			'(Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl
				ws_prSetR ws_prSetR))
		# A run with the code, operands and labels replaced is a set
		(theorem F ws_bhRunSet ((C K V L F U Mem C2 K2 L2 class))
			#"ws_isSet (ws_run C K V L F U Mem) -> ws_isSet C2 -> ws_isSet K2 -> ws_isSet L2 -> ws_isSet (ws_run C2 K2 V L2 F U Mem)"
			'(exp @ exp @ exp @ sylc ws_prSet (La1i @ ws_natSet pZeroNat) @ sylc ws_prSet anllr @ sylc
				ws_prSet anlr @ sylc ws_prSet
				(Lsyl ws_prSetL @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR an3l) @ sylc ws_prSet anr @
				sylc ws_prSet
				(Lsyl ws_prSetL @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl
					ws_prSetR an3l)
				(Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl
					ws_prSetR an3l)))
		(theorem F ws_bhTysR ((M Root L R G Z W Ls Fs Mem class))
			#"ws_guest M Root L R G Z W Ls Fs Mem -> ws_tys R"
			(with-dummies (aux1 aux2 aux3 aux4)
				`(!! opsUse r (sylc ws_fctxPop ,(ws-proj 3 6) ,(ws-proj 2 6)) @ Lsyl ,(ws-proj 1 3) @ Lsyl anr
					anr)))
		# The arity of the top part of a typed split stack fits
		(theorem F ws_bhLe ((A B K class))
			#"ws_tys A -> ws_tys B -> ws_stk (ws_app A B) K -> ws_le (ws_len A) (ws_len K)"
			'(exp @ exp @ word_ltI (Lsyl seq_nat @ Lsyl ws_tysSeq anlr) @ mEqTrd
				(DaddS1 (Lsyl seq_nat @ Lsyl ws_tysSeq anll) (Lsyl seq_nat @ Lsyl ws_tysSeq anlr))
				(Tsuceqd @ Lsyl Teqcom @ mEqTrd (Lsyl ws_stkLen anr)
					(Lsyl ws_lenOf @ sylc ws_appSeq (Lsyl ws_tysSeq anll) (Lsyl ws_tysSeq anlr)))))
		# `opsUse` for several witnesses at once
		(theorem F ws_bhUse2
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ Lcom12 @ exp h))
		(theorem F ws_bhUse3
			((bound x y z set) (G Q wff) (P (wff x y z)) (n #"G -> E. x E. y E. z P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ Lcom12 @ exp h))
		(theorem F ws_bhUse4
			((bound x y z w set) (G Q wff) (P (wff x y z w)) (n #"G -> E. x E. y E. z E. w P")
				(h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ !! eex w @ Lcom12 @ exp h))
		# Label types are type lists: an induction over the label pushes
		(theorem F ws_bhTcI ((X class) (bound y set)) #"ws_tys X -> X e. {y | ws_tys y}"
			'(!! opsUse a ws_tysSet @ Lsyl (!! iex a) @ iand anr @ mpbird
				(La1i @ mBeta @ Lsyl ws_tysCong (bi2i mSetEq)) @ mpbird (Lsyl ws_tysCong anr) anl))
		(theorem F ws_bhTcE ((S N V X class) (bound y set))
			#"seq_of S N {y | ws_tys y} -> ws_nth S V X -> ws_tys X"
			'(exp @ !! ws_bhUse2 i b anr @ mpbid (Lsyl ws_tysCong @ Lsyl anr anr) @ Lsyl
				(bi1i @ mBeta @ Lsyl ws_tysCong (bi2i mSetEq)) @ anrd @ sylc seq_bound anll
				(Lsyl anlr anr)))
		(theorem F ws_bhSeqLen ((S N V class)) #"seq_of S N V -> seq_of S (ws_len S) V"
			'(mpbird (Lsyl seq_lenCong ws_lenOf) Lid))
		(theorem F ws_bhLstepCong ((F L R A B A2 B2 class))
			#"A = A2 -> B = B2 -> (ws_lstep F L R A B <-> ws_lstep F L R A2 B2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ws-ccw ws-cw '(ws_lstep F L R A B) '(A B) '(A2 B2) 2))))
		(theorem F ws_bhLrelAt ((F L R class) (u w set))
			#"iterEdge u w (ws_lrel F L R) <-> ws_lstep F L R u w"
			'(!! relationAt aux1 aux2 @ exp @ sylc ws_bhLstepCong (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))
		(theorem F ws_bhInvAt ((u w set) (bound a b y set))
			#"iterEdge u w (relationClass a b (seq_of (ws_fst (ws_snd b)) (ws_len (ws_fst (ws_snd b))) {y | ws_tys y})) <-> seq_of (ws_fst (ws_snd w)) (ws_len (ws_fst (ws_snd w))) {y | ws_tys y}"
			'(relationAt @ exp @ bitrd
				(Lsyl seq_ofCong @ Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl (bi2i mSetEq) anr)
				(Lsyl seq_lenCong @ Lsyl ws_lenEq @ Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl (bi2i mSetEq) anr)))
		(theorem F ws_bhStable ((F L R class) (s set) (bound a b y set))
			#"s = ws_lc mz (seq_cons R bytes_empty) R -> ws_tys R -> foldStable s (ws_lrel F L R) (relationClass a b (seq_of (ws_fst (ws_snd b)) (ws_len (ws_fst (ws_snd b))) {y | ws_tys y}))"
			(with-dummies (aux1)
				`(exp @ iand
					(!! iald e @ exp @ Lsyl (bi2i ws_bhInvAt) @ Lsyl ws_bhSeqLen @ mpbird
						(Lsyl seq_ofCong @ mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl anl anl)
							(La1i ws_fst1))
						(sylc ws_consSeq (Lsyl ws_bhTcI @ Lsyl anr anl) (La1i seq_emptySeq)))
					(!! iald n @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ Lsyl (bi2i ws_bhInvAt)
						@ !! ws_bhUse4 x t z o (Lsyl (bi1i ws_bhLrelAt) anr) @ Lsyl ws_bhSeqLen @ mpbird
						(Lsyl seq_ofCong @ mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl anll anr)
							(La1i ws_fst1))
						(sylc ws_consSeq (Lsyl ws_bhTcI @ Lsyl ,(ws-proj 1 6) @ Lsyl anr anr)
							(Lsyl (bi1i ws_bhInvAt) @ Lsyl ,(ws-proj 2 4) anl))))))
		(theorem F ws_bhLabTys ((F L R Ls G Z V Fl class))
			#"ws_lctx F L R Ls G Z -> ws_tys R -> ws_nth G V Fl -> ws_tys Fl"
			'(exp @ exp @ !! ws_bhUse3 s t k anll @ sylc ws_bhTcE
				(mpbid
					(Lsyl seq_ofCong @ mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl anlr anr)
						(La1i ws_fst1)) @ Lsyl (bi1i (!! ws_bhInvAt aux1 aux2 aux3)) @ sylc foldInduction
					(sylc ws_bhStable (Lsyl anll anr) (Lsyl anlr anl)) (Lsyl anr anr)) (Lsyl anr anl)))
		(define (ws-bh-g k h) (list 'Lsyl (ws-proj k 6) h))
		(define (ws-bh-guest h lc)
			(list 'iand
				(list 'iand
					(list 'iand (list 'iand (list 'iand (ws-bh-g 1 h) (ws-bh-g 2 h)) (ws-bh-g 3 h)) lc)
					(ws-bh-g 5 h)) (ws-bh-g 6 h)))
		(theorem F ws_bhGuestPop ((M Root L R G Z W Ls Fs Mem Ls2 G2 Z2 class))
			#"ws_guest M Root L R G Z W Ls Fs Mem -> ws_lctx (ws_funcs M) L R Ls2 G2 Z2 -> ws_guest M Root L R G2 Z2 W Ls2 Fs Mem"
			`(exp ,(ws-bh-guest 'anl 'anr)))
		(theorem F ws_bhXSet ((C K V Ls F U Mem X L class))
			#"ws_isSet (ws_run C K V Ls F U Mem) -> Ls = ws_cons X L -> ws_isSet X"
			'(exp @ Lsyl ws_prSetL @ mpbid (Lsyl ws_isSetCong anr)
				(Lsyl ws_prSetL @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR anl)))
		# Results `R` above `K` returned to the top frame
		(theorem F ws_bhRetTo ((M Root L R G Z W Ls Fs Mem C Kr K U0 class))
			#"ws_isSet (ws_run C Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk (ws_app R K) Kr -> ws_tys K -> ws_sty M Root (ws_return Kr Fs Mem)"
			`(exp @ exp @ exp @ Lmpd ,(ws-bh-g 6 'anllr) @ Lmpd anr @ Lmpd anlr @ Lmpd ,(ws-bh-g 3 'anllr) @
				Lmpd ,(ws-bh-g 2 'anllr) @ Lmpd ,(ws-bh-g 1 'anllr) @ sylc ws_hReturn (Lsyl ws_stkSet anlr)
				(Lsyl ws_bhMemSet an3l)))
		# `return` under a label bubbles out of it
		(theorem F ws_bhRetCons ((M B Root L R G Z W Ls Fs Mem Kr K Bc V U0 X Ls2 G2 Z2 T O class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tRet V) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk (ws_app R K) Kr -> ws_tys K -> Ls = ws_cons X Ls2 -> ws_lctx (ws_funcs M) L R Ls2 G2 Z2 -> ws_lok (ws_funcs M) L R G2 Z2 X T Z O -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tRet V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(tac-bind
						(ws-cc '(ws_next M B (ws_run (ws_cons (ws_inst ws_tRet V) Bc) Kr W Ls Fs U0 Mem)) 'Ls)
						(lambda (%u4)
							(tac-return
								`(exp @ exp @ exp @ exp @ exp @ exp @ mpbird (Lsyl ws_bhStyCong @ mEqTrd (Lsyl ,%u4 ,(ws-proj 5 7)) (La1i @ mEqTr (ws_doRet ws_runLive ws_getCode) ws_ruleRetBubble)) @ Lmpd (mpbid (Lsyl ws_bhStkCong @ Lmpd (Lsyl ws_tysSeq @ Lsyl ws_stkTys @ Lsyl ,(ws-proj 5 6) ,(ws-proj 7 7)) @ sylc ws_appAssoc (Lsyl ws_bhTysR ,(ws-proj 2 7)) ,(ws-proj 4 7)) (sylc ws_stkApp ,(ws-proj 3 7) (Lsyl ,(ws-proj 5 6) ,(ws-proj 7 7)))) @ Lmpd (sylc ws_ctypeRet (La1i @ ws_natSet pZeroNat) (sylc ws_tysApp ,(ws-proj 4 7) (Lsyl ws_stkTys @ Lsyl ,(ws-proj 5 6) ,(ws-proj 7 7)))) @ sylc ws_styGuest (Lmpd (Lsyl anlr @ Lsyl ws_lctxSeq ,(ws-proj 6 7)) @ Lmpd (Lsyl ws_stkSet @ sylc ws_stkApp ,(ws-proj 3 7) (Lsyl ,(ws-proj 5 6) ,(ws-proj 7 7))) @ sylc ws_bhRunSet ,(ws-proj 1 7) (La1i @ ws_prSet (ws_prSet (ws_natSet ,(ws-nat 17)) (ws_natSet pZeroNat)) (ws_natSet pZeroNat))) (sylc ws_bhGuestPop ,(ws-proj 2 7) ,(ws-proj 6 7)))))))))
		(theorem F pub ws_pRet ((M B Root L R G Z W Ls Fs Mem Kr K Bc V U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tRet V) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk (ws_app R K) Kr -> ws_tys K -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tRet V) Bc) Kr W Ls Fs U0 Mem))"
			(mm1-proof
				(tac-bind
					(ws-cc '(ws_next M B (ws_run (ws_cons (ws_inst ws_tRet V) Bc) Kr W Ls Fs U0 Mem)) 'Ls)
					(lambda (%u6)
						(tac-return
							`(exp @ exp @ exp @ casesda
								(mpbird (Lsyl ws_bhStyCong @ mEqTrd (Lsyl ,%u6 anr) (La1i @ mEqTr (ws_doRet ws_runLive ws_getCode) ws_ruleRetTop)) (Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ sylc ws_bhRetTo (Lsyl an3l anl) (Lsyl anllr anl)))
								(!! ws_bhUse4 g z t o (sylc ws_lctxPop (Lsyl ,(ws-proj 4 6) @ Lsyl anllr anl) anr) @ Lmpd (Lsyl ,(ws-proj 5 5) anr) @ Lmpd (Lsyl ,(ws-proj 4 5) anr) @ Lmpd (Lsyl ,(ws-proj 1 5) anr) @ Lmpd (Lsyl anr anll) @ Lmpd (Lsyl anlr anll) @ sylc ws_bhRetCons (Lsyl an3l anll) (Lsyl anllr anll))))))))
		# `br` steps in implication form
		(theorem F ws_bhImplicit ((O I R K V L0 F U Mem class))
			#"L0 = mz -> I = mz -> ws_cBr (ws_run (ws_cons (ws_inst O I) R) K V L0 F U Mem) = ws_return K F Mem"
			'(exp @ mEqTrd (Lsyl ws_ifT @ mEqTrd (La1i ws_getLabels) anl) @ mEqTrd
				(Lsyl ws_ifT @ mEqTrd (La1i ws_getImmR) anr)
				(La1i @ ws_returnEq ws_getStack ws_getFrames ws_getMem)))
		(theorem F ws_bhBubble ((O I D R K V L0 F U Mem X L class))
			#"L0 = ws_cons X L -> pNat D -> I = ms D -> ws_cBr (ws_run (ws_cons (ws_inst O I) R) K V L0 F U Mem) = ws_run (ws_cons (ws_inst ws_tBr D) mz) (ws_app K (ws_lOuter X)) V L F U Mem"
			'(exp @ exp @ mEqTrd
				(Lsyl ws_ifF @ mtbird (Lsyl Teqeq1 @ mEqTrd (La1i ws_getLabels) anll) (La1i ws_prNe)) @ mEqTrd
				(Lsyl ws_ifF @ mtbird (Lsyl Teqeq1 @ mEqTrd (La1i ws_getImmR) anr) (Lsyl pPeano1 anlr)) @
				ws_runEqd
				(ws_prEqd
					(ws_prEqd (La1i mEqId)
						(mEqTrd (Lsyl ws_predEq @ mEqTrd (La1i ws_getImmR) anr) (Lsyl ws_predS anlr)))
					(La1i mEqId))
				(sylc ws_appEq (La1i ws_getStack)
					(Lsyl ws_lOuterEq @ Lsyl ws_hdOf @ mEqTrd (La1i ws_getLabels) anll)) (La1i ws_getVars)
				(Lsyl ws_tlOf @ mEqTrd (La1i ws_getLabels) anll) (La1i ws_getFrames) (La1i ws_getUsed)
				(La1i ws_getMem)))
		(define (ws-bh-lbl n) (list 'mEqTrd '(La1i ws_getLabels) (ws-proj 1 n)))
		(define (ws-bh-hd n) (list 'Lsyl 'ws_hdOf (ws-bh-lbl n)))
		(theorem F ws_bhUseBlock ((O I R K V L0 F U Mem X L N class))
			#"L0 = ws_cons X L -> I = mz -> ws_lKind X = mz -> ws_lN X = N -> ws_le N (ws_len K) -> ws_cBr (ws_run (ws_cons (ws_inst O I) R) K V L0 F U Mem) = ws_run (ws_lAfter X) (ws_app (seq_take K N) (ws_lOuter X)) V L F U Mem"
			`(exp @ exp @ exp @ exp @ mEqTrd
				(Lsyl ws_ifF @ mtbird (Lsyl Teqeq1 ,(ws-bh-lbl 5)) (La1i ws_prNe)) @ mEqTrd
				(Lsyl ws_ifT @ mEqTrd (La1i ws_getImmR) ,(ws-proj 2 5)) @ mEqTrd
				(Lsyl ws_ifT @ mEqTrd (Lsyl ws_fstEq ,(ws-bh-hd 5)) ,(ws-proj 3 5)) @ mEqTrd
				(Lsyl ws_ifT @ mpbird
					(sylc ws_leCong (mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq ,(ws-bh-hd 5)) ,(ws-proj 4 5))
						(La1i @ ws_lenEq ws_getStack)) anr) @ ws_runEqd
				(Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ,(ws-bh-hd 5))
				(sylc ws_appEq
					(sylc ws_takeEq (La1i ws_getStack)
						(mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq ,(ws-bh-hd 5)) ,(ws-proj 4 5)))
					(Lsyl ws_lOuterEq ,(ws-bh-hd 5))) (La1i ws_getVars) (Lsyl ws_tlOf ,(ws-bh-lbl 5))
				(La1i ws_getFrames) (La1i ws_getUsed) (La1i ws_getMem)))
		(theorem F ws_bhUseLoop ((O I R K V L0 F U Mem X L P class))
			#"L0 = ws_cons X L -> I = mz -> ws_lKind X = ms P -> pNat P -> ws_le P (ws_len K) -> ws_cBr (ws_run (ws_cons (ws_inst O I) R) K V L0 F U Mem) = ws_run (ws_lBody X) (seq_take K P) V L0 F U Mem"
			`(exp @ exp @ exp @ exp @ mEqTrd
				(Lsyl ws_ifF @ mtbird (Lsyl Teqeq1 ,(ws-bh-lbl 5)) (La1i ws_prNe)) @ mEqTrd
				(Lsyl ws_ifT @ mEqTrd (La1i ws_getImmR) ,(ws-proj 2 5)) @ mEqTrd
				(Lsyl ws_ifF @ mtbird (Lsyl Teqeq1 @ mEqTrd (Lsyl ws_fstEq ,(ws-bh-hd 5)) ,(ws-proj 3 5))
					(Lsyl pPeano1 anlr)) @ mEqTrd
				(Lsyl ws_ifT @ mpbird
					(sylc ws_leCong
						(mEqTrd (Lsyl ws_predEq @ mEqTrd (Lsyl ws_fstEq ,(ws-bh-hd 5)) ,(ws-proj 3 5))
							(Lsyl ws_predS anlr)) (La1i @ ws_lenEq ws_getStack)) anr) @ ws_runEqd
				(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ,(ws-bh-hd 5))
				(sylc ws_takeEq (La1i ws_getStack)
					(mEqTrd (Lsyl ws_predEq @ mEqTrd (Lsyl ws_fstEq ,(ws-bh-hd 5)) ,(ws-proj 3 5))
						(Lsyl ws_predS anlr))) (La1i ws_getVars) (La1i ws_getLabels) (La1i ws_getFrames)
				(La1i ws_getUsed) (La1i ws_getMem)))
		(theorem F ws_bhCtypeEx ((F L R G C A Z class) (bound h set))
			#"E. h ws_der F L R (ws_jdg G C mz A Z h) -> ws_ctype F L R G C A Z"
			'(!! eex h ws_ctypeDer))
		(theorem F ws_bhCtypeCongG ((F L R G G2 C A Z class))
			#"G = G2 -> (ws_ctype F L R G C A Z <-> ws_ctype F L R G2 C A Z)"
			(mm1-proof (ws-cw '(ws_ctype F L R G C A Z) 'G)))
		(theorem F ws_bhLctxCong ((F L R Ls Ls2 G Z class))
			#"Ls = Ls2 -> (ws_lctx F L R Ls G Z <-> ws_lctx F L R Ls2 G Z)"
			(mm1-proof (ws-cw '(ws_lctx F L R Ls G Z) 'Ls)))
		(theorem F ws_bhNthCong ((S S2 V V2 X class)) #"S = S2 -> V = V2 -> (ws_nth S V X <-> ws_nth S2 V2 X)"
			(mm1-proof (ws-ccw ws-cw '(ws_nth S V X) '(S V) '(S2 V2) 2)))
		(theorem F ws_bhSeqOf ((S class)) #"ws_isSeq S -> seq_of S (ws_len S) seq_univ"
			'(!! opsUse n Lid @ Lsyl ws_bhSeqLen anr))
		(theorem F ws_bhNthNat ((S V X class)) #"ws_isSeq S -> ws_nth S V X -> pNat V"
			'(exp @ sylc ws_nthNat (Lsyl ws_bhSeqOf anl) anr))
		# The top frame takes `R` results
		(theorem F ws_bhFrameN ((M Root Fs R class))
			#"ws_fctx M Root Fs R -> ~ Fs = mz -> ws_fN (ws_fst Fs) = ws_len R"
			(with-dummies (aux1 aux2 aux3 aux4) '(exp @ !! opsUse r (sylc ws_fctxPop anl anr) @ Lsyl anr @ Lsyl anl @ Lsyl anr anr)))
		# End of code steps in implication form
		(theorem F ws_bhEndFrame ((C K V L0 F U Mem class))
			#"L0 = mz -> ~ F = mz -> ws_len K = ws_fN (ws_fst F) -> ws_cEnd (ws_run C K V L0 F U Mem) = ws_return K F Mem"
			'(exp @ exp @ mEqTrd (Lsyl ws_ifT @ mEqTrd (La1i ws_getLabels) anll) @ mEqTrd
				(Lsyl ws_ifF @ mtbird (La1i @ Teqeq1 ws_getFrames) anlr) @ mEqTrd
				(Lsyl ws_ifT @ mpbird
					(Teqeqd (La1i @ ws_lenEq ws_getStack) (La1i @ ws_fstEq @ ws_fstEq ws_getFrames)) anr)
				(La1i @ ws_returnEq ws_getStack ws_getFrames ws_getMem)))
		(theorem F ws_bhEndLabel ((C K V L0 F U Mem X L class))
			#"L0 = ws_cons X L -> ws_len K = ws_lN X -> ws_cEnd (ws_run C K V L0 F U Mem) = ws_run (ws_lAfter X) (ws_app K (ws_lOuter X)) V L F U Mem"
			`(exp @ mEqTrd (Lsyl ws_ifF @ mtbird (Lsyl Teqeq1 ,(ws-bh-lbl 2)) (La1i ws_prNe)) @ mEqTrd
				(Lsyl ws_ifT @ mpbird
					(Teqeqd (La1i @ ws_lenEq ws_getStack) (Lsyl ws_fstEq @ Lsyl ws_sndEq ,(ws-bh-hd 2))) anr)
				@ ws_runEqd (Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ,(ws-bh-hd 2))
				(sylc ws_appEq (La1i ws_getStack) (Lsyl ws_lOuterEq ,(ws-bh-hd 2))) (La1i ws_getVars)
				(Lsyl ws_tlOf ,(ws-bh-lbl 2)) (La1i ws_getFrames) (La1i ws_getUsed) (La1i ws_getMem)))
		(define (ws-bh-c k) (list 'Lsyl (ws-proj k 4) 'anl))
		(define (ws-bh-p k) (list 'Lsyl (ws-proj k 5) 'anr))
		(define (ws-bh-o k) (list 'Lsyl (ws-proj k 6) (ws-bh-p 5)))
		(theorem F pub ws_pEnd ((M B Root L R G Z W Ls Fs Mem Kr U0 class))
			#"ws_isSet (ws_run mz Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk Z Kr -> ws_sty M Root (ws_next M B (ws_run mz Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2 aux3 aux4)
				`(exp @ exp @ casesda
					(mpbird
						(Lsyl ws_bhStyCong @ mEqTrd (La1i @ ws_doEnd ws_runLive ws_getCode) @ Lmpd
							(mEqTrd (Lsyl ws_stkLen anlr) @ mEqTrd
								(Lsyl ws_lenEq @ Lsyl anr @ Lsyl ws_lctxNil @ mpbid (Lsyl ws_bhLctxCong anr) ,(ws-bh-g 4 'anllr))
								@ Lsyl Teqcom @ sylc ws_bhFrameN ,(ws-bh-g 3 'anllr) ,(ws-bh-g 2 'anllr)) @
							sylc ws_bhEndFrame anr ,(ws-bh-g 2 'anllr))
						(Lmpd (La1i ws_tysEmpty) @ Lmpd
							(mpbird
								(Lsyl ws_bhStkCong @ Lsyl ws_appEmptyR @ Lsyl ws_tysSeq @ Lsyl ws_bhTysR anllr)
								@ mpbid
								(Lsyl ws_bhStkCong @ Lsyl anr @ Lsyl ws_lctxNil @ mpbid (Lsyl ws_bhLctxCong anr) ,(ws-bh-g 4 'anllr))
								anlr) @ sylc ws_bhRetTo an3l anllr))
					(!! ws_bhUse4 g z t o (sylc ws_lctxPop ,(ws-bh-g 4 'anllr) anr) @ mpbird
						(Lsyl ws_bhStyCong @ mEqTrd (La1i @ ws_doEnd ws_runLive ws_getCode) @ sylc
							ws_bhEndLabel ,(ws-bh-p 1)
							(mEqTrd (Lsyl ws_stkLen ,(ws-bh-c 3)) (Lsyl Teqcom ,(ws-bh-o 3)))) @ Lmpd
						(sylc ws_stkApp ,(ws-bh-c 3) ,(ws-bh-o 5)) @ Lmpd ,(ws-bh-o 6) @ sylc ws_styGuest
						(Lmpd (Lsyl anlr @ Lsyl ws_lctxSeq ,(ws-bh-p 4)) @ Lmpd
							(Lsyl ws_stkSet @ sylc ws_stkApp ,(ws-bh-c 3) ,(ws-bh-o 5)) @ sylc ws_bhRunSet
							,(ws-bh-c 1)
							(Lsyl ws_sndSet @ Lsyl ws_sndSet @ Lsyl ws_sndSet @ Lsyl ws_sndSet @ sylc
								ws_bhXSet ,(ws-bh-c 1) ,(ws-bh-p 1)))
						(sylc ws_bhGuestPop ,(ws-bh-c 2) ,(ws-bh-p 4))))))
		(theorem F pub ws_pRootEnd ((M B Root Kr W U0 Mem class))
			#"ws_isSet (ws_run mz Kr W mz mz U0 Mem) -> ws_stk Root Kr -> ws_memInv M Mem -> ws_sty M Root (ws_next M B (ws_run mz Kr W mz mz U0 Mem))"
			'(exp @ exp @ mpbird (La1i @ ws_bhStyCong @ mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot)
				@ Lmpd anr @ sylc ws_styOk
				(sylc ws_prSet (La1i @ ws_natSet @ pSuccNat pZeroNat)
					(sylc ws_prSet (Lsyl ws_stkSet anlr) (Lsyl ws_bhMemSet anll))) anlr))
		(define (ws-bh-exps n p) (if (= n 0) p (list 'exp (ws-bh-exps (- n 1) p))))
		(define (ws-bh-l k h) (list 'Lsyl (ws-proj k 6) h))
		# `br 0` to a block label continues after the block
		(theorem F ws_bhBrBlock ((M B Root L R G Z W Ls Fs Mem Kr K Bc V U0 X Ls2 G2 Z2 T O class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk (ws_app Z K) Kr -> ws_tys K -> Ls = ws_cons X Ls2 -> V = mz -> ws_lKind X = mz -> ws_lctx (ws_funcs M) L R Ls2 G2 Z2 -> ws_lok (ws_funcs M) L R G2 Z2 X T Z O -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				(let*
					((j (lambda (k) (ws-proj k 9))) (l (lambda (k) (ws-bh-l k 'anr)))
						(stk
							`(sylc ws_stkApp (Lsyl anll (Lmpd ,(j 3) (sylc ws_stkSplit ,(l 2) ,(j 4)))) ,(l 5))))
					(ws-bh-exps 8
						`(mpbird
							(Lsyl ws_bhStyCong
								(mEqTrd (La1i (ws_doBr ws_runLive ws_getCode)) (Lmpd (Lmpd ,(j 3) (sylc ws_bhLe ,(l 2) ,(j 4))) (Lmpd ,(l 3) (Lmpd ,(j 7) (sylc ws_bhUseBlock ,(j 5) ,(j 6)))))))
							(Lmpd ,stk
								(Lmpd ,(l 6) (sylc ws_styGuest (Lmpd (Lsyl anlr (Lsyl ws_lctxSeq ,(j 8))) (Lmpd (Lsyl ws_stkSet ,stk) (sylc ws_bhRunSet ,(j 1) (Lsyl ws_sndSet (Lsyl ws_sndSet (Lsyl ws_sndSet (Lsyl ws_sndSet (sylc ws_bhXSet ,(j 1) ,(j 5))))))))) (sylc ws_bhGuestPop ,(j 2) ,(j 8))))))))))
		# `br 0` to a loop label re-enters the loop body
		(theorem F ws_bhBrLoop ((M B Root L R G Z W Ls Fs Mem Kr K Bc V U0 X Ls2 G2 T class) (bound h set))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk (ws_app T K) Kr -> ws_tys K -> Ls = ws_cons X Ls2 -> V = mz -> ws_lKind X = ms (ws_len T) -> ws_tys T -> G = seq_cons T G2 -> E. h ws_der (ws_funcs M) L R (ws_jdg (seq_cons T G2) (ws_lBody X) mz T Z h) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem))"
			(let*
				((j (lambda (k) (ws-proj k 10)))
					(stk `(Lsyl anll (Lmpd ,(j 3) (sylc ws_stkSplit ,(j 8) ,(j 4))))))
				(ws-bh-exps 9
					`(mpbird
						(Lsyl ws_bhStyCong
							(mEqTrd (La1i (ws_doBr ws_runLive ws_getCode)) (Lmpd (Lmpd ,(j 3) (sylc ws_bhLe ,(j 8) ,(j 4))) (Lmpd (Lsyl seq_nat (Lsyl ws_tysSeq ,(j 8))) (Lmpd ,(j 7) (sylc ws_bhUseLoop ,(j 5) ,(j 6)))))))
						(Lmpd ,stk
							(Lmpd (mpbird (Lsyl ws_bhCtypeCongG ,(j 9)) (Lsyl ws_bhCtypeEx ,(j 10))) (sylc ws_styGuest (Lmpd (Lsyl anlr (Lsyl ws_lctxSeq ,(ws-bh-g 4 (j 2)))) (Lmpd (Lsyl ws_stkSet ,stk) (sylc ws_bhRunSet ,(j 1) (Lsyl ws_fstSet (Lsyl ws_sndSet (Lsyl ws_sndSet (sylc ws_bhXSet ,(j 1) ,(j 5)))))))) ,(j 2))))))))
		# `br (d + 1)` leaves the innermost label as a `br d`
		(theorem F ws_bhBrDeep ((M B Root L R G Z W Ls Fs Mem Kr K Bc V U0 X Ls2 G2 Z2 T O Fl D class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_stk (ws_app Fl K) Kr -> ws_tys K -> Ls = ws_cons X Ls2 -> V = ms D -> pNat D -> ws_nth G2 D Fl -> ws_tys Fl -> ws_lctx (ws_funcs M) L R Ls2 G2 Z2 -> ws_lok (ws_funcs M) L R G2 Z2 X T Z O -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				(let*
					((j (lambda (k) (ws-proj k 11))) (l (lambda (k) (ws-bh-l k 'anr)))
						(stk
							`(mpbid
								(Lsyl ws_bhStkCong (Lmpd (Lsyl ws_tysSeq (Lsyl ws_stkTys ,(l 5))) (sylc ws_appAssoc ,(j 9) ,(j 4))))
								(sylc ws_stkApp ,(j 3) ,(l 5)))))
					(ws-bh-exps 10
						`(mpbird
							(Lsyl ws_bhStyCong
								(mEqTrd (La1i (ws_doBr ws_runLive ws_getCode)) (Lmpd ,(j 6) (sylc ws_bhBubble ,(j 5) ,(j 7)))))
							(Lmpd ,stk
								(Lmpd (Lmpd (sylc ws_tysApp ,(j 4) (Lsyl ws_stkTys ,(l 5))) (sylc ws_ctypeBr (La1i (ws_natSet pZeroNat)) ,(j 8))) (sylc ws_styGuest (Lmpd (Lsyl anlr (Lsyl ws_lctxSeq ,(j 10))) (Lmpd (Lsyl ws_stkSet ,stk) (sylc ws_bhRunSet ,(j 1) (sylc ws_prSet (sylc ws_prSet (La1i (ws_natSet ,(ws-nat 14))) (Lsyl ws_natSet ,(j 7))) (La1i (ws_natSet pZeroNat)))))) (sylc ws_bhGuestPop ,(j 2) ,(j 10))))))))))
		(define (ws-bh-appR acc as) (if (null? as) acc (ws-bh-appR (list 'Lmpd (car as) acc) (cdr as))))
		(define (ws-bh-app th as) (ws-bh-appR (list 'sylc th (car as) (car (cdr as))) (cdr (cdr as))))
		(define (ws-bh-up p) (list 'Lsyl p 'anl))
		# `br` under a popped label `X` of type `T`
		(theorem F ws_bhBrLab ((M B Root L R G Z W Ls Fs Mem Kr K Bc V U0 X Ls2 G2 Z2 T O Fl class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_nth G V Fl -> ws_stk (ws_app Fl K) Kr -> ws_tys K -> Ls = ws_cons X Ls2 -> G = seq_cons T G2 -> ws_isSeq G2 -> ws_lctx (ws_funcs M) L R Ls2 G2 Z2 -> ws_lok (ws_funcs M) L R G2 Z2 X T Z O -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem))"
			(with-dummies (aux1 aux2 aux3 aux4)
				(let*
					((j (lambda (k) (ws-proj k 10))) (l (lambda (k) (ws-bh-l k (j 10))))
						(z (lambda (k) (ws-bh-up (j k))))
						(flt
							`(Lmpd (mpbid (sylc ws_bhNthCong ,(z 7) anr) ,(z 3))
								(sylc ws_nthHead (Lsyl ws_tysSet ,(ws-bh-up (l 1))) (Lsyl ws_bhSeqOf ,(z 8)))))
						(zb (lambda (k) (ws-bh-up (z k)))) (s (lambda (k) (ws-bh-up (j k)))))
					(ws-bh-exps 9
						`(Lmpd
							(Lsyl ws_natCases
								(sylc ws_bhNthNat (Lsyl anll (Lsyl ws_lctxSeq ,(ws-bh-g 4 (j 2)))) ,(j 3)))
							(eorda
								(Lmpd ,(ws-bh-up (l 4)) (eorda ,(ws-bh-app 'ws_bhBrBlock (list (zb 1) (zb 2) (list 'mpbid (list 'Lsyl 'ws_bhStkCong (list 'sylc 'ws_appEq (list 'mEqTrd (ws-bh-up flt) '(Lsyl anr anr)) '(La1i mEqId))) (zb 4)) (zb 5) (zb 6) '(Lsyl anr anl) '(Lsyl anl anr) (zb 9) (zb 10))) ,(ws-bh-app 'ws_bhBrLoop (list (zb 1) (zb 2) (list 'mpbid (list 'Lsyl 'ws_bhStkCong (list 'sylc 'ws_appEq (ws-bh-up flt) '(La1i mEqId))) (zb 4)) (zb 5) (zb 6) '(Lsyl anr anl) '(Lsyl anl anr) (list 'Lsyl (l 1) '(Lsyl anl anl)) (zb 7) '(Lsyl anr anr)))))
								,(ws-bh-app 'ws_bhBrDeep (list (s 1) (s 2) (s 4) (s 5) (s 6) '(Lsyl anr anr) '(Lsyl anl anr) (list 'Lmpd (list 'mpbid (list 'sylc 'ws_bhNthCong (s 7) '(Lsyl anr anr)) (s 3)) (list 'sylc 'ws_nthTail (list 'Lsyl 'ws_bhSeqOf (s 8)) '(Lsyl anl anr))) (list 'Lmpd (s 3) (list 'sylc 'ws_bhLabTys (ws-bh-g 4 (s 2)) (list 'Lsyl 'ws_bhTysR (s 2)))) (s 9) (s 10)))))))))
		(theorem F pub ws_pBr ((M B Root L R G Z W Ls Fs Mem Kr K Bc V Fl U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_nth G V Fl -> ws_stk (ws_app Fl K) Kr -> ws_tys K -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tBr V) Bc) Kr W Ls Fs U0 Mem))"
			(let*
				((p (lambda (k) (ws-bh-up (ws-proj k 5))))
					(q (lambda (k) (list 'Lsyl (ws-proj k 5) '(Lsyl anl anl))))
					(r (lambda (k) (list 'Lsyl (ws-proj k 5) 'anr)))
					(vo
						`(sylc ws_nthOne (Lsyl ws_tysSet (Lsyl ws_bhTysR ,(p 2)))
							(mpbid (sylc ws_bhNthCong (Lsyl anl (Lsyl ws_lctxNil (mpbid (Lsyl ws_bhLctxCong anr) ,(ws-bh-g 4 (p 2))))) (La1i mEqId)) ,(p 3)))))
				(ws-bh-exps 4
					`(casesda
						(mpbird
							(Lsyl ws_bhStyCong (mEqTrd (La1i (ws_doBr ws_runLive ws_getCode)) (sylc ws_bhImplicit anr (Lsyl anl ,vo))))
							(Lmpd ,(p 5) (Lmpd (mpbid (Lsyl ws_bhStkCong (sylc ws_appEq (Lsyl anr ,vo) (La1i mEqId))) ,(p 4)) (sylc ws_bhRetTo ,(p 1) ,(p 2)))))
						(!! ws_bhUse4 g z t o (sylc ws_lctxPop ,(ws-bh-g 4 (p 2)) anr)
							,(ws-bh-app 'ws_bhBrLab (list (q 1) (q 2) (q 3) (q 4) (q 5) (r 1) (r 2) (r 3) (r 4) (r 5))))))))))
