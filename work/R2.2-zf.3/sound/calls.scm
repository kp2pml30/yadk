# Transpiled once from R2.2-zf.3/sound/calls.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.3 sound calls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.3 sound arith) F) R2.2-zf.3/sound/arith:)
		(only (R2.2-zf.3 core cong) ws-cc ws-cw)
		(only (R2.2-zf.3 run step) ws-nat)
		(only (R2.2-zf.3 validation validation) ws-ccw ws-mcw ws-proj))
	(export F ws-cl-fa ws-cl-bad ws-cl-arity ws-cl-args ws-cl-body ws-cl-fu)
	(begin
		(define F (unit "R2.2-zf.3/sound/calls"))
		(import-unit F R2.2-zf.3/sound/arith:F)
		# Opaque congruences
		(theorem F ws_clStyCong ((M Root S T class)) #"S = T -> (ws_sty M Root S <-> ws_sty M Root T)"
			(mm1-proof (tac-bind (ws-cw '(ws_sty M Root S) 'S) (lambda (%v1) (fresh %v1)))))
		(theorem F ws_clStkCong ((A K A2 K2 class)) #"A = A2 -> K = K2 -> (ws_stk A K <-> ws_stk A2 K2)"
			(mm1-proof (tac-bind (ws-ccw '(ws_stk A K) '(A K) '(A2 K2) 2) (lambda (%v2) (fresh %v2)))))
		(theorem F ws_clCtypeCong ((F L R G C A Z L2 R2 G2 C2 A2 Z2 class))
			#"L = L2 -> R = R2 -> G = G2 -> C = C2 -> A = A2 -> Z = Z2 -> (ws_ctype F L R G C A Z <-> ws_ctype F L2 R2 G2 C2 A2 Z2)"
			(mm1-proof
				(tac-bind (ws-ccw '(ws_ctype F L R G C A Z) '(L R G C A Z) '(L2 R2 G2 C2 A2 Z2) 6)
					(lambda (%v3) (fresh %v3)))))
		(theorem F ws_clLctxCong ((F L R Ls G Z L2 R2 Ls2 G2 Z2 class))
			#"L = L2 -> R = R2 -> Ls = Ls2 -> G = G2 -> Z = Z2 -> (ws_lctx F L R Ls G Z <-> ws_lctx F L2 R2 Ls2 G2 Z2)"
			(mm1-proof
				(tac-bind (ws-ccw '(ws_lctx F L R Ls G Z) '(L R Ls G Z) '(L2 R2 Ls2 G2 Z2) 5)
					(lambda (%v4) (fresh %v4)))))
		(theorem F ws_clCtypeA ((F L R G C A A2 Z class))
			#"A = A2 -> (ws_ctype F L R G C A Z <-> ws_ctype F L R G C A2 Z)"
			(mm1-proof (tac-bind (ws-cw '(ws_ctype F L R G C A Z) 'A) (lambda (%v5) (fresh %v5)))))
		(theorem F ws_clFctxR ((M Root Fs R R2 class))
			#"R = R2 -> (ws_fctx M Root Fs R <-> ws_fctx M Root Fs R2)"
			(mm1-proof (tac-bind (ws-cw '(ws_fctx M Root Fs R) 'R) (lambda (%v6) (fresh %v6)))))
		(theorem F ws_clNextO ((M B O O2 V Bc Kr W Ls Fs U0 Mem class))
			#"O = O2 -> ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_next M B (ws_run (ws_cons (ws_inst O2 V) Bc) Kr W Ls Fs U0 Mem)"
			(mm1-proof
				(tac-bind
					(tac-bind (ws-cc '(ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) 'O)
						(lambda (%v7) (tac-return (list 'Lsyl 'ws_nextCong %v7)))) (lambda (%v8) (fresh %v8)))))
		# Sets
		(theorem F ws_clEx1
			((G wff) (A class) (bound x set) (P (wff x)) (hA #"G -> ws_isSet A") (h #"G /\ x = A -> P"))
			#"G -> E. x P"
			'(Lmpd hA @ eximd @ exp h))
		(theorem F ws_clSeqSet ((S class)) #"ws_isSeq S -> ws_isSet S"
			(fresh '(eex ws_seqSet)))
		(theorem F ws_clRunParts ((C K V L F U Mem class))
			#"ws_isSet (ws_run C K V L F U Mem) -> ws_isSet C /\ ws_isSet K /\ ws_isSet V /\ ws_isSet L /\ ws_isSet F /\ ws_isSet U /\ ws_isSet Mem"
			(let*
				((r2 '(Lsyl ws_prSetR ws_prSetR)) (r3 `(Lsyl ws_prSetR ,r2)) (r4 `(Lsyl ws_prSetR ,r3))
					(r5 `(Lsyl ws_prSetR ,r4)) (r6 `(Lsyl ws_prSetR ,r5)))
				`(iand
					(iand
						(iand
							(iand
								(iand (iand (Lsyl ws_prSetL ws_prSetR) (Lsyl ws_prSetL ,r2)) (Lsyl ws_prSetL ,r3))
								(Lsyl ws_prSetL ,r4)) (Lsyl ws_prSetL ,r5)) (Lsyl ws_prSetL ,r6))
					(Lsyl ws_prSetR ,r6))))
		(theorem F ws_clRunSet
			((H wff) (C K V L F U Mem class) (h1 #"H -> ws_isSet C") (h2 #"H -> ws_isSet K")
				(h3 #"H -> ws_isSet V") (h4 #"H -> ws_isSet L") (h5 #"H -> ws_isSet F")
				(h6 #"H -> ws_isSet U") (h7 #"H -> ws_isSet Mem"))
			#"H -> ws_isSet (ws_run C K V L F U Mem)"
			'(sylc ws_prSet (La1i (ws_natSet pZeroNat)) @ sylc ws_prSet h1 @ sylc ws_prSet h2 @ sylc ws_prSet
				h3 @ sylc ws_prSet h4 @ sylc ws_prSet h5 @ sylc ws_prSet h6 h7))
		# `pAdd` is always a set: a fold index is finite, so the sum is unique
		(theorem F ws_clFinAt ((n v set) (bound a b set))
			#"iterEdge n v (relationClass a b (finiteNat a)) <-> finiteNat n"
			(fresh '(relationAt @ a1d opsFiniteEq)))
		(theorem F ws_clPlusFin ((a b c set)) #"zPlus a b c -> finiteNat b"
			(fresh
				'(Lsyl (bi1i ws_clFinAt) @ ax_mp
					(iani (!! ax_gen e @ Lsyl (bi2i ws_clFinAt) finiteZero)
						(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
							(bi2i ws_clFinAt) @ sylc finiteStep (Lsyl (bi1i ws_clFinAt) anll) anlr))
					foldInduction)))
		(theorem F ws_clAddSet ((A B class)) #"ws_isSet (pAdd A B)"
			(fresh
				'(cases
					(!! eex a @ !! eex b @ !! eex c @ Lsyl iex @ opsAddPick anll anlr (Lsyl ws_clPlusFin anr)
						anr)
					(mpbird
						(Lsyl ws_isSetCong @ Lsyl (bi2i df_cleq) @ !! iald i @ ibid
							(syl5
								(Lsyl (eximi @ eximi @ eximi anl) (bi1i @ mBeta @ exeqd @ exeqd @ exeqd @ aneq2d elemEq))
								absurd) (La1i @ Lsyl (ax_mp tru (Lcom12 absurd)) (bi1i mEmptyBit)))
						(La1i (ws_natSet pZeroNat))))))
		# `opsUse` for several witnesses at once
		(theorem F ws_clUse2
			((bound x y set) (G Q wff) (P (wff x y)) (n #"G -> E. x E. y P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ Lcom12 @ exp h))
		(theorem F ws_clUse3
			((bound x y z set) (G Q wff) (P (wff x y z)) (n #"G -> E. x E. y E. z P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ Lcom12 @ exp h))
		(theorem F ws_clUse4
			((bound x y z w set) (G Q wff) (P (wff x y z w)) (n #"G -> E. x E. y E. z E. w P")
				(h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ !! eex w @ Lcom12 @ exp h))
		# Label types are type lists: an induction over the label pushes
		(theorem F ws_clTcI ((X class) (bound y set)) #"ws_tys X -> X e. {y | ws_tys y}"
			(fresh
				'(!! opsUse a ws_tysSet @ Lsyl (!! iex a) @ iand anr @ mpbird
					(La1i @ mBeta @ Lsyl ws_tysCong (bi2i mSetEq)) @ mpbird (Lsyl ws_tysCong anr) anl)))
		(theorem F ws_clTcE ((S N V X class) (bound y set))
			#"seq_of S N {y | ws_tys y} -> ws_nth S V X -> ws_tys X"
			(fresh
				'(exp @ !! ws_clUse2 i b anr @ mpbid (Lsyl ws_tysCong @ Lsyl anr anr) @ Lsyl
					(bi1i @ mBeta @ Lsyl ws_tysCong (bi2i mSetEq)) @ anrd @ sylc seq_bound anll
					(Lsyl anlr anr))))
		(theorem F ws_clSeqLen ((S N V class)) #"seq_of S N V -> seq_of S (ws_len S) V"
			'(mpbird (Lsyl seq_lenCong ws_lenOf) Lid))
		(theorem F ws_clLstepCong ((F L R A B A2 B2 class))
			#"A = A2 -> B = B2 -> (ws_lstep F L R A B <-> ws_lstep F L R A2 B2)"
			(mm1-proof (tac-bind (ws-ccw '(ws_lstep F L R A B) '(A B) '(A2 B2) 2) (lambda (%v9) (fresh %v9)))))
		(theorem F ws_clLrelAt ((F L R class) (u w set))
			#"iterEdge u w (ws_lrel F L R) <-> ws_lstep F L R u w"
			(fresh '(relationAt @ exp @ sylc ws_clLstepCong (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))
		(theorem F ws_clInvAt ((u w set) (bound a b y set))
			#"iterEdge u w (relationClass a b (seq_of (ws_fst (ws_snd b)) (ws_len (ws_fst (ws_snd b))) {y | ws_tys y})) <-> seq_of (ws_fst (ws_snd w)) (ws_len (ws_fst (ws_snd w))) {y | ws_tys y}"
			(fresh
				'(relationAt @ exp @ bitrd
					(Lsyl seq_ofCong @ Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl (bi2i mSetEq) anr)
					(Lsyl seq_lenCong @ Lsyl ws_lenEq @ Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl (bi2i mSetEq) anr))))
		(theorem F ws_clStable ((F L R class) (s set) (bound a b y set))
			#"s = ws_lc mz (seq_cons R bytes_empty) R -> ws_tys R -> foldStable s (ws_lrel F L R) (relationClass a b (seq_of (ws_fst (ws_snd b)) (ws_len (ws_fst (ws_snd b))) {y | ws_tys y}))"
			(fresh
				`(exp @ iand
					(!! iald e @ exp @ Lsyl (bi2i ws_clInvAt) @ Lsyl ws_clSeqLen @ mpbird
						(Lsyl seq_ofCong @ mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl anl anl)
							(La1i ws_fst1))
						(sylc ws_consSeq (Lsyl ws_clTcI @ Lsyl anr anl) (La1i seq_emptySeq)))
					(!! iald n @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ Lsyl (bi2i ws_clInvAt)
						@ !! ws_clUse4 x t z o (Lsyl (bi1i ws_clLrelAt) anr) @ Lsyl ws_clSeqLen @ mpbird
						(Lsyl seq_ofCong @ mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl anll anr)
							(La1i ws_fst1))
						(sylc ws_consSeq (Lsyl ws_clTcI @ Lsyl ,(ws-proj 1 6) @ Lsyl anr anr)
							(Lsyl (bi1i ws_clInvAt) @ Lsyl ,(ws-proj 2 4) anl))))))
		(theorem F ws_clLabTys ((F L R Ls G Z V Fl class))
			#"ws_lctx F L R Ls G Z -> ws_tys R -> ws_nth G V Fl -> ws_tys Fl"
			(fresh
				'(exp @ exp @ !! ws_clUse3 s t k anll @ sylc ws_clTcE
					(mpbid
						(Lsyl seq_ofCong @ mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl anlr anr)
							(La1i ws_fst1)) @ Lsyl (bi1i ws_clInvAt) @ sylc foldInduction
						(sylc ws_clStable (Lsyl anll anr) (Lsyl anlr anl)) (Lsyl anr anr)) (Lsyl anr anl))))
		(theorem F ws_clTysR ((M Root L R G Z W Ls Fs Mem class))
			#"ws_guest M Root L R G Z W Ls Fs Mem -> ws_tys R"
			(fresh
				`(!! opsUse r (sylc ws_fctxPop ,(ws-proj 3 6) ,(ws-proj 2 6)) @ Lsyl ,(ws-proj 1 3) @ Lsyl anr
					anr)))
		# The arity of the top part of a typed split stack fits
		(theorem F ws_clLe ((A B K class))
			#"ws_tys A -> ws_tys B -> ws_stk (ws_app A B) K -> ws_le (ws_len A) (ws_len K)"
			'(exp @ exp @ word_ltI (Lsyl seq_nat @ Lsyl ws_tysSeq anlr) @ mEqTrd
				(DaddS1 (Lsyl seq_nat @ Lsyl ws_tysSeq anll) (Lsyl seq_nat @ Lsyl ws_tysSeq anlr))
				(Tsuceqd @ Lsyl Teqcom @ mEqTrd (Lsyl ws_stkLen anr)
					(Lsyl ws_lenOf @ sylc ws_appSeq (Lsyl ws_tysSeq anll) (Lsyl ws_tysSeq anlr)))))
		(theorem F ws_clDerZ ((F L R G C D A Z class) (bound q set))
			#"E. q ws_der F L R (ws_jdg G C D A Z q) -> ws_tys Z"
			(fresh `(eex @ Lsyl (eex ,(ws-proj 2 4)) ws_derInv)))
		# `br_if`: an untaken branch continues, a taken one leaves `br` with a never-run continuation
		(theorem F ws_clBrIfC ((O V Bc Kr W Ls Fs U0 Mem class))
			#"ws_cBrIf (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) = ws_if (Kr = bytes_empty) (ws_bad Mem) (ws_if (ws_at Kr mz = mz) (ws_run Bc (ws_pop Kr) W Ls Fs U0 Mem) (ws_run (ws_cons (ws_inst ws_tBr V) Bc) (ws_pop Kr) W Ls Fs U0 Mem))"
			'(ws_ifEq (Teqeq1 ws_getStack) (ws_prEq mEqId ws_getMem)
				(ws_ifEq (Teqeq1 (ws_atEq ws_getStack mEqId))
					(ws_runEq ws_getRestR (ws_popEq ws_getStack) ws_getVars ws_getLabels ws_getFrames
						ws_getUsed ws_getMem)
					(ws_runEq (ws_prEq (ws_prEq mEqId ws_getImmR) ws_getRestR) (ws_popEq ws_getStack)
						ws_getVars ws_getLabels ws_getFrames ws_getUsed ws_getMem))))
		# Direct and tail calls, computed on the table entry `Fn` of the immediate
		(define ws-cl-fa '(ws_atEq mEqId ws_getImmR))
		(define ws-cl-bad '(ws_prEq mEqId ws_getMem))
		(define ws-cl-arity `(ws_leCong (ws_lenEq (ws_fstEq ,ws-cl-fa)) (ws_lenEq ws_getStack)))
		(define ws-cl-args
			`(ws_appEq (ws_revEq (ws_takeEq ws_getStack (ws_lenEq (ws_fstEq ,ws-cl-fa))))
				(ws_repEq (ws_lenEq (ws_fstEq (ws_sndEq (ws_sndEq ,ws-cl-fa)))))))
		(define ws-cl-body `(ws_fstEq (ws_sndEq (ws_sndEq (ws_sndEq ,ws-cl-fa)))))
		(define ws-cl-fu '(ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_fstEq ws_getFrames)))))))
		(theorem F ws_clCallUnf ((M B O I R K V L F U Mem class))
			#"ws_cCall M B (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_if (ws_at (ws_funcs M) I = mz) (ws_bad Mem) (ws_if (ws_le (ws_len (ws_params (ws_at (ws_funcs M) I))) (ws_len K)) (ws_if (ws_le (pAdd U (ws_cost (ws_at (ws_funcs M) I))) B) (ws_run (ws_body (ws_at (ws_funcs M) I)) bytes_empty (ws_args (ws_at (ws_funcs M) I) K) mz (ws_cons (ws_frame (ws_len (ws_results (ws_at (ws_funcs M) I))) R (seq_drop K (ws_len (ws_params (ws_at (ws_funcs M) I)))) V L U) F) (pAdd U (ws_cost (ws_at (ws_funcs M) I))) Mem) (ws_budget Mem)) (ws_bad Mem))"
			`(ws_ifEq (Teqeq1 ,ws-cl-fa) ,ws-cl-bad
				(ws_ifEq ,ws-cl-arity
					(ws_ifEq (ws_leCong (pAddEq ws_getUsed (ws_costEq ,ws-cl-fa)) mEqId)
						(ws_runEq ,ws-cl-body mEqId ,ws-cl-args mEqId
							(ws_prEq
								(ws_frameEq (ws_lenEq (ws_fstEq @ ws_sndEq ,ws-cl-fa)) ws_getRestR (ws_dropEq ws_getStack (ws_lenEq (ws_fstEq ,ws-cl-fa))) ws_getVars ws_getLabels ws_getUsed)
								ws_getFrames) (pAddEq ws_getUsed (ws_costEq ,ws-cl-fa)) ws_getMem) ,ws-cl-bad)
					,ws-cl-bad)))
		(theorem F ws_clCallFn ((B Fn Fn2 R K V L F U Mem class))
			#"Fn = Fn2 -> ws_if (Fn = mz) (ws_bad Mem) (ws_if (ws_le (ws_len (ws_params Fn)) (ws_len K)) (ws_if (ws_le (pAdd U (ws_cost Fn)) B) (ws_run (ws_body Fn) bytes_empty (ws_args Fn K) mz (ws_cons (ws_frame (ws_len (ws_results Fn)) R (seq_drop K (ws_len (ws_params Fn))) V L U) F) (pAdd U (ws_cost Fn)) Mem) (ws_budget Mem)) (ws_bad Mem)) = ws_if (Fn2 = mz) (ws_bad Mem) (ws_if (ws_le (ws_len (ws_params Fn2)) (ws_len K)) (ws_if (ws_le (pAdd U (ws_cost Fn2)) B) (ws_run (ws_body Fn2) bytes_empty (ws_args Fn2 K) mz (ws_cons (ws_frame (ws_len (ws_results Fn2)) R (seq_drop K (ws_len (ws_params Fn2))) V L U) F) (pAdd U (ws_cost Fn2)) Mem) (ws_budget Mem)) (ws_bad Mem))"
			(mm1-proof
				(tac-bind
					(ws-cc
						'(ws_if (wceq Fn (mz)) (ws_bad Mem)
							(ws_if (ws_le (ws_len (ws_params Fn)) (ws_len K))
								(ws_if (ws_le (pAdd U (ws_cost Fn)) B) (ws_run (ws_body Fn) (bytes_empty) (ws_args Fn K) (mz) (ws_cons (ws_frame (ws_len (ws_results Fn)) R (seq_drop K (ws_len (ws_params Fn))) V L U) F) (pAdd U (ws_cost Fn)) Mem) (ws_budget Mem))
								(ws_bad Mem))) 'Fn) (lambda (%v10) (fresh %v10)))))
		(theorem F ws_clCallAt ((M B O I R K V L F U Mem Fn class))
			#"ws_at (ws_funcs M) I = Fn -> ws_cCall M B (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_if (Fn = mz) (ws_bad Mem) (ws_if (ws_le (ws_len (ws_params Fn)) (ws_len K)) (ws_if (ws_le (pAdd U (ws_cost Fn)) B) (ws_run (ws_body Fn) bytes_empty (ws_args Fn K) mz (ws_cons (ws_frame (ws_len (ws_results Fn)) R (seq_drop K (ws_len (ws_params Fn))) V L U) F) (pAdd U (ws_cost Fn)) Mem) (ws_budget Mem)) (ws_bad Mem))"
			'(mEqTrd (La1i ws_clCallUnf) ws_clCallFn))
		(theorem F ws_clTailUnf ((M B O I R K V L F U Mem class))
			#"ws_cTail M B (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_if (ws_at (ws_funcs M) I = mz) (ws_bad Mem) (ws_if (F = mz) (ws_bad Mem) (ws_if (ws_le (ws_len (ws_params (ws_at (ws_funcs M) I))) (ws_len K)) (ws_if (ws_le (pAdd (ws_fUsed (ws_fst F)) (ws_cost (ws_at (ws_funcs M) I))) B) (ws_run (ws_body (ws_at (ws_funcs M) I)) bytes_empty (ws_args (ws_at (ws_funcs M) I) K) mz F (pAdd (ws_fUsed (ws_fst F)) (ws_cost (ws_at (ws_funcs M) I))) Mem) (ws_budget Mem)) (ws_bad Mem)))"
			`(ws_ifEq (Teqeq1 ,ws-cl-fa) ,ws-cl-bad
				(ws_ifEq (Teqeq1 ws_getFrames) ,ws-cl-bad
					(ws_ifEq ,ws-cl-arity
						(ws_ifEq (ws_leCong (pAddEq ,ws-cl-fu (ws_costEq ,ws-cl-fa)) mEqId)
							(ws_runEq ,ws-cl-body mEqId ,ws-cl-args mEqId ws_getFrames
								(pAddEq ,ws-cl-fu (ws_costEq ,ws-cl-fa)) ws_getMem) ,ws-cl-bad) ,ws-cl-bad))))
		(theorem F ws_clTailFn ((B Fn Fn2 K F Mem class))
			#"Fn = Fn2 -> ws_if (Fn = mz) (ws_bad Mem) (ws_if (F = mz) (ws_bad Mem) (ws_if (ws_le (ws_len (ws_params Fn)) (ws_len K)) (ws_if (ws_le (pAdd (ws_fUsed (ws_fst F)) (ws_cost Fn)) B) (ws_run (ws_body Fn) bytes_empty (ws_args Fn K) mz F (pAdd (ws_fUsed (ws_fst F)) (ws_cost Fn)) Mem) (ws_budget Mem)) (ws_bad Mem))) = ws_if (Fn2 = mz) (ws_bad Mem) (ws_if (F = mz) (ws_bad Mem) (ws_if (ws_le (ws_len (ws_params Fn2)) (ws_len K)) (ws_if (ws_le (pAdd (ws_fUsed (ws_fst F)) (ws_cost Fn2)) B) (ws_run (ws_body Fn2) bytes_empty (ws_args Fn2 K) mz F (pAdd (ws_fUsed (ws_fst F)) (ws_cost Fn2)) Mem) (ws_budget Mem)) (ws_bad Mem)))"
			(mm1-proof
				(tac-bind
					(ws-cc
						'(ws_if (wceq Fn (mz)) (ws_bad Mem)
							(ws_if (wceq F (mz)) (ws_bad Mem)
								(ws_if (ws_le (ws_len (ws_params Fn)) (ws_len K)) (ws_if (ws_le (pAdd (ws_fUsed (ws_fst F)) (ws_cost Fn)) B) (ws_run (ws_body Fn) (bytes_empty) (ws_args Fn K) (mz) F (pAdd (ws_fUsed (ws_fst F)) (ws_cost Fn)) Mem) (ws_budget Mem)) (ws_bad Mem))))
						'Fn) (lambda (%v11) (fresh %v11)))))
		(theorem F ws_clTailAt ((M B O I R K V L F U Mem Fn class))
			#"ws_at (ws_funcs M) I = Fn -> ws_cTail M B (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_if (Fn = mz) (ws_bad Mem) (ws_if (F = mz) (ws_bad Mem) (ws_if (ws_le (ws_len (ws_params Fn)) (ws_len K)) (ws_if (ws_le (pAdd (ws_fUsed (ws_fst F)) (ws_cost Fn)) B) (ws_run (ws_body Fn) bytes_empty (ws_args Fn K) mz F (pAdd (ws_fUsed (ws_fst F)) (ws_cost Fn)) Mem) (ws_budget Mem)) (ws_bad Mem)))"
			'(mEqTrd (La1i ws_clTailUnf) ws_clTailFn))
		# A caller frame for a callee returning `Rn`, over a typed running function
		(theorem F ws_clFokBody ((F R Rn Ls C Ko Vs L G Z K L2 G2 Z2 K2 class))
			#"L = L2 /\ G = G2 /\ Z = Z2 /\ K = K2 -> (ws_lctx F L R Ls G Z /\ ws_ctype F L R G C (ws_app Rn K) Z /\ ws_stk K Ko /\ ws_stk L Vs <-> ws_lctx F L2 R Ls G2 Z2 /\ ws_ctype F L2 R G2 C (ws_app Rn K2) Z2 /\ ws_stk K2 Ko /\ ws_stk L2 Vs)"
			(mm1-proof
				(tac-bind
					(ws-mcw
						'(wa
							(wa (wa (ws_lctx F L R Ls G Z) (ws_ctype F L R G C (ws_app Rn K) Z)) (ws_stk K Ko))
							(ws_stk L Vs)) '(L G Z K) '(L2 G2 Z2 K2) 4) (lambda (%v12) (fresh %v12)))))
		(theorem F ws_clFokI
			((H wff) (M Root Fs R N C Ko Vs Ls U Rn L G Z K class) (hr #"H -> ws_tys Rn")
				(hn #"H -> N = ws_len Rn") (hf #"H -> ~ Fs = mz") (hl #"H -> ws_isSet L")
				(hg #"H -> ws_isSet G") (hz #"H -> ws_isSet Z") (hk #"H -> ws_isSet K")
				(h1 #"H -> ws_lctx (ws_funcs M) L R Ls G Z")
				(h2 #"H -> ws_ctype (ws_funcs M) L R G C (ws_app Rn K) Z") (h3 #"H -> ws_stk K Ko")
				(h4 #"H -> ws_stk L Vs"))
			#"H -> ws_fok M Root Fs R (ws_frame N C Ko Vs Ls U) Rn"
			(fresh
				`(iand (iand hr (mEqTrd (La1i ws_fstPr) hn)) @ Lsyl orr @ iand hf @ ws_clEx1 hl @ ws_clEx1
					(Lsyl hg anl) @ ws_clEx1 (Lsyl hz anll) @ ws_clEx1 (Lsyl hk an3l) @ mpbird
					(Lsyl ws_clFokBody @ iand (iand (iand ,(ws-proj 2 5) ,(ws-proj 3 5)) ,(ws-proj 4 5)) anr)
					(iand
						(iand
							(iand
								(mpbird (La1i (ws_clLctxCong mEqId mEqId ws_fst4 mEqId mEqId)) (Lsyl h1 an4l))
								(mpbird (La1i (ws_clCtypeCong mEqId mEqId mEqId ws_fst1 mEqId mEqId)) (Lsyl h2 an4l)))
							(mpbird (La1i (ws_clStkCong mEqId ws_fst2)) (Lsyl h3 an4l)))
						(mpbird (La1i (ws_clStkCong mEqId ws_fst3)) (Lsyl h4 an4l))))))
		# Entering `Fn` on frames `Fs` with slot usage `Uc`, unless the budget `B` refuses it
		(theorem F ws_clEntry
			((H wff) (M Root I Fn Fs Kr B Uc Mem S class)
				(hx
					#"H -> S = ws_if (ws_le Uc B) (ws_run (ws_body Fn) bytes_empty (ws_args Fn Kr) mz Fs Uc Mem) (ws_budget Mem)")
				(hs #"H -> ws_isSet Fs") (hu #"H -> ws_isSet Uc") (hm #"H -> ws_isSet Mem")
				(hv #"H -> ws_valid M") (hn #"H -> ws_nth (ws_funcs M) I Fn") (hf #"H -> ~ Fs = mz")
				(hc #"H -> ws_fctx M Root Fs (ws_rev (ws_results Fn))")
				(hk #"H -> ws_stk (ws_rev (ws_params Fn)) (seq_take Kr (ws_len (ws_params Fn)))")
				(hi #"H -> ws_memInv M Mem"))
			#"H -> ws_sty M Root S"
			'(mpbird (Lsyl ws_clStyCong hx) @ casesda
				(mpbird (Lsyl ws_clStyCong @ Lsyl ws_ifT anr) @ Lmpd (Lsyl hi anl) @ Lmpd (Lsyl hk anl) @ Lmpd
					(Lsyl hc anl) @ Lmpd (Lsyl hf anl) @ Lmpd (Lsyl hn anl) @ Lmpd (Lsyl hv anl) @ Lmpd
					(Lsyl hm anl) @ sylc ws_hEntry (Lsyl hs anl) (Lsyl hu anl))
				(mpbird (Lsyl ws_clStyCong @ Lsyl ws_ifF anr) @ sylc ws_styBudget (Lsyl hm anl) (Lsyl hi anl))))
		(theorem F pub ws_pBrIf ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V Fl U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tBrIf /\ ws_nth G V Fl /\ N = seq_cons mz Fl /\ U = Fl) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(fresh
				(let*
					((g `(Lsyl ,(ws-proj 1 4) anlr)) (tk `(Lsyl ,(ws-proj 3 4) anlr))
						(nth `(Lsyl ,(ws-proj 2 4) anr)) (rp '(Lsyl ws_clRunParts anll))
						(tf `(Lmpd ,nth (sylc ws_clLabTys (Lsyl ,(ws-proj 4 6) ,g) (Lsyl ws_clTysR ,g))))
						(ap `(Lmpd (Lsyl ws_tysSeq ,tk) (sylc ws_appCons (La1i (ws_natSet pZeroNat)) ,tf)))
						(s1
							`(mpbid
								(sylc ws_clStkCong (mEqTrd (sylc ws_appEq (Lsyl ,(ws-proj 3 4) anr) (La1i mEqId)) ,ap) (La1i mEqId))
								(Lsyl ,(ws-proj 2 4) anlr)))
						(un
							`(Lmpd (sylc ws_tysApp ,tf ,tk)
								(sylc ws_stkUncons ,s1 (La1i (ws_natSet pZeroNat)))))
						(ne
							`(mpbird (noteqd (Lsyl Teqeq1 (Lsyl anll ,un)))
								(Lsyl ws_consNe (Lsyl ws_vtSet (Lsyl anlr ,un)))))
						(nx
							`(mEqTrd (Lsyl ws_clNextO (Lsyl ,(ws-proj 1 4) anr))
								(mEqTrd (La1i (mEqTr (ws_doBrIf ws_runLive ws_getCode) ws_clBrIfC)) (Lsyl ws_ifF ,ne))))
						(bc `(Lsyl ws_prSetR (Lsyl ,(ws-proj 1 7) ,rp)))
						(st
							`(ws_clRunSet ,bc (Lsyl ws_stkSet (Lsyl anr ,un)) (Lsyl ,(ws-proj 3 7) ,rp)
								(Lsyl ,(ws-proj 4 7) ,rp) (Lsyl ,(ws-proj 5 7) ,rp) (Lsyl ,(ws-proj 6 7) ,rp)
								(Lsyl ,(ws-proj 7 7) ,rp)))
						(sb
							`(ws_clRunSet
								(sylc ws_prSet (sylc ws_prSet (La1i (ws_natSet ,(ws-nat 14))) (Lsyl ws_prSetR (Lsyl ws_prSetL (Lsyl ,(ws-proj 1 7) ,rp)))) ,bc)
								(Lsyl ws_stkSet (Lsyl anr ,un)) (Lsyl ,(ws-proj 3 7) ,rp)
								(Lsyl ,(ws-proj 4 7) ,rp) (Lsyl ,(ws-proj 5 7) ,rp) (Lsyl ,(ws-proj 6 7) ,rp)
								(Lsyl ,(ws-proj 7 7) ,rp)))
						(ct
							`(mpbid (Lsyl ws_clCtypeA (sylc ws_appEq (Lsyl ,(ws-proj 4 4) anr) (La1i mEqId)))
								(Lsyl (eex ws_ctypeDer) (Lsyl ,(ws-proj 4 4) anlr)))))
					`(exp
						(exp
							(casesda
								(mpbird (Lsyl ws_clStyCong (mEqTrd (Lsyl ,nx anl) (Lsyl ws_ifT anr))) (Lsyl (Lmpd (Lsyl anr ,un) (Lmpd ,ct (sylc ws_styGuest ,st ,g))) anl))
								(mpbird (Lsyl ws_clStyCong (mEqTrd (Lsyl ,nx anl) (Lsyl ws_ifF anr))) (Lsyl (Lmpd (Lsyl anr ,un) (Lmpd (Lmpd ,tk (sylc ws_ctypeBr ,bc ,nth)) (sylc ws_styGuest ,sb ,g))) anl))))))))
		(theorem F pub ws_pCall ((M B Root L R G Z W Ls Fs Mem Kr K N U Bc O V Fl U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem) -> ws_simple M Root L R G Z W Ls Fs Mem Kr K N U Bc -> (O = ws_tCall /\ ws_nth (ws_funcs M) V Fl /\ N = ws_rev (ws_params Fl) /\ U = ws_rev (ws_results Fl)) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst O V) Bc) Kr W Ls Fs U0 Mem))"
			(fresh
				(let*
					((g `(Lsyl ,(ws-proj 1 4) anlr)) (tk `(Lsyl ,(ws-proj 3 4) anlr))
						(der `(Lsyl ,(ws-proj 4 4) anlr)) (nth `(Lsyl ,(ws-proj 2 4) anr))
						(rp '(Lsyl ws_clRunParts anll))
						(vf `(sylc ws_validFunc (Lsyl ,(ws-proj 1 6) ,g) ,nth))
						(fo `(Lsyl ,(ws-proj 1 3) ,vf)) (ft `(Lsyl ws_funcOkTys ,fo))
						(tp `(Lsyl ,(ws-proj 1 3) ,ft)) (tr `(Lsyl ,(ws-proj 2 3) ,ft))
						(lr `(Lsyl ws_lenRev ,tp))
						(sk
							`(mpbid
								(sylc ws_clStkCong (sylc ws_appEq (Lsyl ,(ws-proj 3 4) anr) (La1i mEqId)) (La1i mEqId))
								(Lsyl ,(ws-proj 2 4) anlr)))
						(sp `(Lmpd ,sk (sylc ws_stkSplit (Lsyl ws_tysRev ,tp) ,tk)))
						(ka
							`(mpbid (sylc ws_clStkCong (La1i mEqId) (sylc ws_takeEq (La1i mEqId) ,lr))
								(Lsyl ,(ws-proj 1 3) ,sp)))
						(ko
							`(mpbid (sylc ws_clStkCong (La1i mEqId) (sylc ws_dropEq (La1i mEqId) ,lr))
								(Lsyl ,(ws-proj 2 3) ,sp)))
						(ar
							`(mpbid (sylc ws_leCong ,lr (La1i mEqId))
								(Lmpd ,sk (sylc ws_clLe (Lsyl ws_tysRev ,tp) ,tk))))
						(nx
							`(mEqTrd (Lsyl ws_clNextO (Lsyl ,(ws-proj 1 4) anr))
								(mEqTrd (La1i (ws_doCall ws_runLive ws_getCode)) (mEqTrd (Lsyl ws_clCallAt (Lsyl ,(ws-proj 2 3) ,vf)) (mEqTrd (Lsyl ws_ifF (Lsyl ws_funcOkNe ,fo)) (Lsyl ws_ifT ,ar))))))
						(xs
							`(sylc ws_prSet (Lsyl ws_natSet (Lsyl seq_nat (Lsyl ws_tysSeq ,tr)))
								(sylc ws_prSet (Lsyl ws_prSetR (Lsyl ,(ws-proj 1 7) ,rp)) (sylc ws_prSet (Lsyl ws_stkSet ,ko) (sylc ws_prSet (Lsyl ,(ws-proj 3 7) ,rp) (sylc ws_prSet (Lsyl ,(ws-proj 4 7) ,rp) (Lsyl ,(ws-proj 6 7) ,rp)))))))
						(ok
							`(ws_clFokI (Lsyl ws_tysRev ,tr) (Lsyl Teqcom (Lsyl ws_lenRev ,tr))
								(Lsyl ,(ws-proj 2 6) ,g)
								(Lsyl ws_tysSet (Lsyl ws_stkTys (Lsyl ,(ws-proj 5 6) ,g)))
								(Lsyl ws_clSeqSet (Lsyl ,(ws-proj 1 3) (Lsyl ws_lctxSeq (Lsyl ,(ws-proj 4 6) ,g))))
								(Lsyl ws_tysSet (Lsyl ws_clDerZ ,der)) (Lsyl ws_tysSet ,tk)
								(Lsyl ,(ws-proj 4 6) ,g)
								(mpbid (Lsyl ws_clCtypeA (sylc ws_appEq (Lsyl ,(ws-proj 4 4) anr) (La1i mEqId))) (Lsyl (eex ws_ctypeDer) ,der))
								,ko (Lsyl ,(ws-proj 5 6) ,g)))
						(fc `(Lmpd ,ok (sylc ws_fctxPush (Lsyl ,(ws-proj 3 6) ,g) ,xs))))
					`(exp
						(exp
							(ws_clEntry ,nx (sylc ws_prSet ,xs (Lsyl ,(ws-proj 5 7) ,rp)) (La1i ws_clAddSet)
								(Lsyl ,(ws-proj 7 7) ,rp) (Lsyl ,(ws-proj 1 6) ,g) ,nth (La1i ws_prNe) ,fc ,ka
								(Lsyl ,(ws-proj 6 6) ,g)))))))
		(theorem F pub ws_pTail ((M B Root L R G Z W Ls Fs Mem Kr K Bc V Fl U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tTail V) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_nth (ws_funcs M) V Fl -> ws_rev (ws_results Fl) = R -> ws_stk (ws_app (ws_rev (ws_params Fl)) K) Kr -> ws_tys K -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tTail V) Bc) Kr W Ls Fs U0 Mem))"
			(fresh
				(let*
					((g (ws-proj 2 6)) (nth (ws-proj 3 6)) (sk (ws-proj 5 6)) (tk (ws-proj 6 6))
						(rp `(Lsyl ws_clRunParts ,(ws-proj 1 6)))
						(vf `(sylc ws_validFunc (Lsyl ,(ws-proj 1 6) ,g) ,nth))
						(fo `(Lsyl ,(ws-proj 1 3) ,vf)) (tp `(Lsyl ,(ws-proj 1 3) (Lsyl ws_funcOkTys ,fo)))
						(lr `(Lsyl ws_lenRev ,tp))
						(sp `(Lmpd ,sk (sylc ws_stkSplit (Lsyl ws_tysRev ,tp) ,tk)))
						(ka
							`(mpbid (sylc ws_clStkCong (La1i mEqId) (sylc ws_takeEq (La1i mEqId) ,lr))
								(Lsyl ,(ws-proj 1 3) ,sp)))
						(ar
							`(mpbid (sylc ws_leCong ,lr (La1i mEqId))
								(Lmpd ,sk (sylc ws_clLe (Lsyl ws_tysRev ,tp) ,tk))))
						(nx
							`(mEqTrd (La1i (ws_doTail ws_runLive ws_getCode))
								(mEqTrd (Lsyl ws_clTailAt (Lsyl ,(ws-proj 2 3) ,vf)) (mEqTrd (Lsyl ws_ifF (Lsyl ws_funcOkNe ,fo)) (mEqTrd (Lsyl ws_ifF (Lsyl ,(ws-proj 2 6) ,g)) (Lsyl ws_ifT ,ar)))))))
					`(exp
						(exp
							(exp
								(exp (exp (ws_clEntry ,nx (Lsyl ,(ws-proj 5 7) ,rp) (La1i ws_clAddSet) (Lsyl ,(ws-proj 7 7) ,rp) (Lsyl ,(ws-proj 1 6) ,g) ,nth (Lsyl ,(ws-proj 2 6) ,g) (mpbird (Lsyl ws_clFctxR ,(ws-proj 4 6)) (Lsyl ,(ws-proj 3 6) ,g)) ,ka (Lsyl ,(ws-proj 6 6) ,g))))))))))
		(theorem F pub ws_pRootCall ((M B Root Kr W U0 Mem class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tCall mz) mz) Kr W mz mz U0 Mem) -> ws_valid M -> ws_stk (ws_rev (ws_params (ws_f0 M))) Kr -> Root = ws_rev (ws_results (ws_f0 M)) -> ws_memInv M Mem -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tCall mz) mz) Kr W mz mz U0 Mem))"
			(fresh
				(let*
					((sk (ws-proj 3 5)) (re (ws-proj 4 5)) (rp `(Lsyl ws_clRunParts ,(ws-proj 1 5)))
						(nth `(Lsyl ws_validF0 ,(ws-proj 2 5))) (vf `(sylc ws_validFunc ,(ws-proj 2 5) ,nth))
						(fo `(Lsyl ,(ws-proj 1 3) ,vf)) (ft `(Lsyl ws_funcOkTys ,fo))
						(tp `(Lsyl ,(ws-proj 1 3) ,ft)) (tr `(Lsyl ,(ws-proj 2 3) ,ft))
						(lr `(Lsyl ws_lenRev ,tp)) (sq `(Lsyl ws_stkSeq ,sk))
						(de `(mEqTrd (sylc ws_dropEq (La1i mEqId) (Lsyl Teqcom ,lr)) (Lsyl ws_dropAll ,sq)))
						(te `(mEqTrd (sylc ws_takeEq (La1i mEqId) (Lsyl Teqcom ,lr)) (Lsyl ws_takeAll ,sq)))
						(ka `(mpbird (sylc ws_clStkCong (La1i mEqId) ,te) ,sk))
						(ar
							`(mpbird (sylc ws_leCong (La1i mEqId) (mEqTrd (Lsyl ws_stkLen ,sk) ,lr))
								(Lsyl ordLtSuccSelf (Lsyl seq_nat (Lsyl ws_tysSeq ,tp)))))
						(nx
							`(mEqTrd (La1i (ws_doCall ws_runLive ws_getCode))
								(mEqTrd (Lsyl ws_clCallAt (Lsyl ,(ws-proj 2 3) ,vf)) (mEqTrd (Lsyl ws_ifF (Lsyl ws_funcOkNe ,fo)) (Lsyl ws_ifT ,ar)))))
						(z '(La1i (ws_natSet pZeroNat)))
						(xs
							`(sylc ws_prSet (Lsyl ws_natSet (Lsyl seq_nat (Lsyl ws_tysSeq ,tr)))
								(sylc ws_prSet ,z (sylc ws_prSet (mpbird (Lsyl ws_isSetCong ,de) (La1i (ws_tysSet ws_tysEmpty))) (sylc ws_prSet (Lsyl ,(ws-proj 3 7) ,rp) (sylc ws_prSet ,z (Lsyl ,(ws-proj 6 7) ,rp)))))))
						(rs `(mpbird (Lsyl ws_isSetCong ,re) (Lsyl ws_tysSet (Lsyl ws_tysRev ,tr))))
						(ok
							`(iand
								(iand (Lsyl ws_tysRev ,tr) (mEqTrd (La1i ws_fstPr) (Lsyl Teqcom (Lsyl ws_lenRev ,tr))))
								(Lsyl orl (iand (iand (iand (iand (iand (La1i mEqId) (La1i mEqId)) (Lsyl Teqcom ,re)) (La1i ws_fst1)) (La1i ws_fst4)) (mEqTrd (La1i ws_fst2) ,de)))))
						(fc `(Lmpd ,ok (sylc ws_fctxPush (Lsyl ws_fctxBase ,rs) ,xs))))
					`(exp
						(exp
							(exp
								(exp (ws_clEntry ,nx (sylc ws_prSet ,xs ,z) (La1i ws_clAddSet) (Lsyl ,(ws-proj 7 7) ,rp) ,(ws-proj 2 5) ,nth (La1i ws_prNe) ,fc ,ka ,(ws-proj 5 5)))))))))))
