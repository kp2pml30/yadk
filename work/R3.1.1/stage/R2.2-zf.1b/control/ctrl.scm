# Transpiled once from R3.1.1/stage/R2.2-zf.1b/control/ctrl.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b control ctrl)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b data data) F) R3.1.1/stage/R2.2-zf.1b/data/data:))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/control/ctrl"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/data/data:F)
		# Label: kind (`mz` block, `ms mz` loop), result arity, body (loop re-entry), enclosing operands, continuation
		(def F ws_label ((Kd N Body Outer After class)) class
			#"ws_pr Kd (ws_pr N (ws_pr Body (ws_pr Outer After)))")
		(def F ws_lKind ((X class)) class #"ws_fst X")
		(def F ws_lN ((X class)) class #"ws_fst (ws_snd X)")
		(def F ws_lBody ((X class)) class #"ws_fst (ws_snd (ws_snd X))")
		(def F ws_lOuter ((X class)) class #"ws_fst (ws_snd (ws_snd (ws_snd X)))")
		(def F ws_lAfter ((X class)) class #"ws_snd (ws_snd (ws_snd (ws_snd X)))")
		# Caller frame: result arity, resume code, caller operands, locals, labels, saved slot usage
		(def F ws_frame ((N Rest Outer Vs Ls U class)) class
			#"ws_pr N (ws_pr Rest (ws_pr Outer (ws_pr Vs (ws_pr Ls U))))")
		(def F ws_fN ((X class)) class #"ws_fst X")
		(def F ws_fResume ((X class)) class #"ws_fst (ws_snd X)")
		(def F ws_fOuter ((X class)) class #"ws_fst (ws_snd (ws_snd X))")
		(def F ws_fVars ((X class)) class #"ws_fst (ws_snd (ws_snd (ws_snd X)))")
		(def F ws_fLabels ((X class)) class #"ws_fst (ws_snd (ws_snd (ws_snd (ws_snd X))))")
		(def F ws_fUsed ((X class)) class #"ws_snd (ws_snd (ws_snd (ws_snd (ws_snd X))))")
		# `A <= B` on naturals; `D - 1` for `D = ms d`
		(def F ws_le ((A B class)) wff #"paLT A (ms B)")
		(def F ws_pred ((D class) (dummy d x set)) class #"{x | E. d (finiteNat d /\ D = ms d /\ x es. d)}")
		# 4.3 Step/ctxt-label: block and loop push a label and run the body on an empty operand stack
		(def F ws_cBlock ((S class)) class
			#"ws_run (ws_snd (ws_imm S)) bytes_empty (ws_vars S) (ws_cons (ws_label mz (ws_len (ws_fst (ws_imm S))) (ws_snd (ws_imm S)) (ws_stack S) (ws_rest S)) (ws_labels S)) (ws_frames S) (ws_used S) (ws_mem S)")
		(def F ws_cLoop ((S class)) class
			#"ws_run (ws_snd (ws_imm S)) bytes_empty (ws_vars S) (ws_cons (ws_label (ms mz) (ws_len (ws_fst (ws_imm S))) (ws_snd (ws_imm S)) (ws_stack S) (ws_rest S)) (ws_labels S)) (ws_frames S) (ws_used S) (ws_mem S)")
		# Return to the top caller frame: `N` results above the caller operands; locals, labels and usage restored
		(def F ws_restore ((K Fr Fs Mem class)) class
			#"ws_if (ws_le (ws_fN Fr) (ws_len K)) (ws_run (ws_fResume Fr) (ws_app (seq_take K (ws_fN Fr)) (ws_fOuter Fr)) (ws_fVars Fr) (ws_fLabels Fr) Fs (ws_fUsed Fr) Mem) (ws_bad Mem)")
		(def F ws_return ((K F Mem class)) class
			#"ws_if (F = mz) (ws_bad Mem) (ws_restore K (ws_fst F) (ws_snd F) Mem)")
		# `br d`: depth 0 uses the innermost label (a loop re-enters its body, a block keeps its result arity);
		# deeper targets cross one label per step; with no label, depth 0 is the implicit function label
		(def F ws_useLabel ((S class)) class
			#"ws_if (ws_lKind (ws_fst (ws_labels S)) = ms mz) (ws_run (ws_lBody (ws_fst (ws_labels S))) bytes_empty (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_mem S)) (ws_if (ws_le (ws_lN (ws_fst (ws_labels S))) (ws_len (ws_stack S))) (ws_run (ws_lAfter (ws_fst (ws_labels S))) (ws_app (seq_take (ws_stack S) (ws_lN (ws_fst (ws_labels S)))) (ws_lOuter (ws_fst (ws_labels S)))) (ws_vars S) (ws_snd (ws_labels S)) (ws_frames S) (ws_used S) (ws_mem S)) (ws_bad (ws_mem S)))")
		(def F ws_cBr ((S class)) class
			#"ws_if (ws_labels S = mz) (ws_if (ws_imm S = mz) (ws_return (ws_stack S) (ws_frames S) (ws_mem S)) (ws_bad (ws_mem S))) (ws_if (ws_imm S = mz) (ws_useLabel S) (ws_run (ws_cons (ws_inst ws_tBr (ws_pred (ws_imm S))) mz) (ws_app (ws_stack S) (ws_lOuter (ws_fst (ws_labels S)))) (ws_vars S) (ws_snd (ws_labels S)) (ws_frames S) (ws_used S) (ws_mem S)))")
		(def F ws_cBrIf ((S class)) class
			#"ws_if (ws_stack S = bytes_empty) (ws_bad (ws_mem S)) (ws_if (ws_v0 S = mz) (ws_run (ws_rest S) (ws_pop (ws_stack S)) (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_mem S)) (ws_run (ws_cons (ws_inst ws_tBr (ws_imm S)) (ws_rest S)) (ws_pop (ws_stack S)) (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_mem S)))")
		# WF6: a frame costs `#params + #locals + peak + 2` value slots; the caller's usage is saved and restored
		(def F ws_cost ((Fn class)) class
			#"pAdd (pAdd (pAdd (ws_len (ws_params Fn)) (ws_len (ws_locals Fn))) (ws_peak Fn)) (ms (ms mz))")
		(def F ws_save ((Fn S class)) class
			#"ws_run (ws_body Fn) bytes_empty (ws_app (ws_rev (seq_take (ws_stack S) (ws_len (ws_params Fn)))) (seq_rep mz (ws_len (ws_locals Fn)))) mz (ws_cons (ws_frame (ws_len (ws_results Fn)) (ws_rest S) (seq_drop (ws_stack S) (ws_len (ws_params Fn))) (ws_vars S) (ws_labels S) (ws_used S)) (ws_frames S)) (pAdd (ws_used S) (ws_cost Fn)) (ws_mem S)")
		# Direct call: lookup, operand arity, then budget admission against the immutable `B` (equality admits)
		(def F ws_enter ((B Fn S class)) class
			#"ws_if (ws_le (ws_len (ws_params Fn)) (ws_len (ws_stack S))) (ws_if (ws_le (pAdd (ws_used S) (ws_cost Fn)) B) (ws_save Fn S) (ws_budget (ws_mem S))) (ws_bad (ws_mem S))")
		(def F ws_cCall ((M B S class)) class
			#"ws_if (ws_at (ws_funcs M) (ws_imm S) = mz) (ws_bad (ws_mem S)) (ws_enter B (ws_at (ws_funcs M) (ws_imm S)) S)")
		# `return` unwinds one label per step, then the frame
		(def F ws_cRet ((S class)) class
			#"ws_if (ws_labels S = mz) (ws_return (ws_stack S) (ws_frames S) (ws_mem S)) (ws_run (ws_cons (ws_inst ws_tRet mz) mz) (ws_app (ws_stack S) (ws_lOuter (ws_fst (ws_labels S)))) (ws_vars S) (ws_snd (ws_labels S)) (ws_frames S) (ws_used S) (ws_mem S))")
		# End of code: exact result arity at a label or frame; the root ends with success
		(def F ws_cEnd ((S class)) class
			#"ws_if (ws_labels S = mz) (ws_if (ws_frames S = mz) (ws_ok (ws_stack S) (ws_mem S)) (ws_if (ws_len (ws_stack S) = ws_fN (ws_fst (ws_frames S))) (ws_return (ws_stack S) (ws_frames S) (ws_mem S)) (ws_bad (ws_mem S)))) (ws_if (ws_len (ws_stack S) = ws_lN (ws_fst (ws_labels S))) (ws_run (ws_lAfter (ws_fst (ws_labels S))) (ws_app (ws_stack S) (ws_lOuter (ws_fst (ws_labels S)))) (ws_vars S) (ws_snd (ws_labels S)) (ws_frames S) (ws_used S) (ws_mem S)) (ws_bad (ws_mem S)))")
		(theorem F ws_prEqd ((G wff) (A B C D class) (h #"G -> A = C") (k #"G -> B = D"))
			#"G -> ws_pr A B = ws_pr C D"
			'(sylc ws_prEq h k))
		(theorem F ws_ifEqd
			((G p q wff) (A B C D class) (h #"G -> (p <-> q)") (k #"G -> A = C") (l #"G -> B = D"))
			#"G -> ws_if p A B = ws_if q C D"
			'(Lmpd l @ sylc ws_ifEq h k))
		(theorem F ws_runEqd
			((G wff) (C K V L F U Mem C2 K2 V2 L2 F2 U2 Mem2 class) (h1 #"G -> C = C2") (h2 #"G -> K = K2")
				(h3 #"G -> V = V2") (h4 #"G -> L = L2") (h5 #"G -> F = F2") (h6 #"G -> U = U2")
				(h7 #"G -> Mem = Mem2"))
			#"G -> ws_run C K V L F U Mem = ws_run C2 K2 V2 L2 F2 U2 Mem2"
			'(Lmpd h7 @ Lmpd h6 @ Lmpd h5 @ Lmpd h4 @ Lmpd h3 @ sylc ws_runEq h1 h2))
		(theorem F pub ws_takeEq ((S T K J class)) #"S = T -> K = J -> seq_take S K = seq_take T J"
			'(exp @ !! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux4 @ aneq2d @ aneqd (aneq2d (Lsyl ordLtCongR anr))
				(!! exeqd aux3 @ aneq2d (Lsyl seq_edgeCong anl))))
		(theorem F pub ws_dropEq ((S T K J class)) #"S = T -> K = J -> seq_drop S K = seq_drop T J"
			'(exp @ !! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux4 @ aneq2d @ aneq2d @ !! exeqd aux3 @ aneqd
				(Teqeq1d (Lsyl Taddeq1 anr)) (Lsyl seq_edgeCong anl)))
		(theorem F pub ws_repEq ((X N M class)) #"N = M -> seq_rep X N = seq_rep X M"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq2d @ aneq1d @ aneq2d ordLtCongR))
		(theorem F pub ws_leCong ((A B C D class)) #"A = C -> B = D -> (ws_le A B <-> ws_le C D)"
			'(exp @ bitrd (Lsyl word_ltCongL anl) (Lsyl ordLtCongR (Lsyl Tsuceq anr))))
		(theorem F pub ws_predEq ((D E class)) #"D = E -> ws_pred D = ws_pred E"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ aneq1d @ aneq2d Teqeq1))
		(theorem F pub ws_costEq ((F G class)) #"F = G -> ws_cost F = ws_cost G"
			'(sylc pAddEq
				(sylc pAddEq
					(sylc pAddEq (Lsyl ws_lenEq ws_fstEq)
						(Lsyl ws_lenEq @ Lsyl ws_fstEq @ Lsyl ws_sndEq ws_sndEq))
					(Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ws_sndEq)) (La1i mEqId)))
		(theorem F pub ws_labelEq ((Kd N Bo Ou Af Kd2 N2 Bo2 Ou2 Af2 class))
			#"Kd = Kd2 -> N = N2 -> Bo = Bo2 -> Ou = Ou2 -> Af = Af2 -> ws_label Kd N Bo Ou Af = ws_label Kd2 N2 Bo2 Ou2 Af2"
			'(exp @ exp @ exp @ exp @ ws_prEqd an4l @ ws_prEqd (Lsyl anr an3l) @ ws_prEqd (Lsyl anr anll) @
				ws_prEqd anlr anr))
		(theorem F pub ws_frameEq ((N Re Ou Vs Ls U N2 Re2 Ou2 Vs2 Ls2 U2 class))
			#"N = N2 -> Re = Re2 -> Ou = Ou2 -> Vs = Vs2 -> Ls = Ls2 -> U = U2 -> ws_frame N Re Ou Vs Ls U = ws_frame N2 Re2 Ou2 Vs2 Ls2 U2"
			'(exp @ exp @ exp @ exp @ exp @ ws_prEqd an5l @ ws_prEqd (Lsyl anr an4l) @ ws_prEqd
				(Lsyl anr an3l) @ ws_prEqd (Lsyl anr anll) @ ws_prEqd anlr anr))
		(theorem F pub ws_restoreEq ((K Fr Fs Mem K2 Fr2 Fs2 Mem2 class))
			#"K = K2 -> Fr = Fr2 -> Fs = Fs2 -> Mem = Mem2 -> ws_restore K Fr Fs Mem = ws_restore K2 Fr2 Fs2 Mem2"
			'(exp @ exp @ exp @ ws_ifEqd (sylc ws_leCong (Lsyl ws_fstEq (Lsyl anr anll)) (Lsyl ws_lenEq an3l))
				(ws_runEqd (Lsyl ws_fstEq @ Lsyl ws_sndEq (Lsyl anr anll))
					(sylc ws_appEq (sylc ws_takeEq an3l (Lsyl ws_fstEq (Lsyl anr anll)))
						(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq (Lsyl anr anll)))
					(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq (Lsyl anr anll))
					(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq
						(Lsyl anr anll)) anlr
					(Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq
						(Lsyl anr anll)) anr) (ws_prEqd (La1i mEqId) anr)))
		(theorem F pub ws_returnEq ((K F Mem K2 F2 Mem2 class))
			#"K = K2 -> F = F2 -> Mem = Mem2 -> ws_return K F Mem = ws_return K2 F2 Mem2"
			'(exp @ exp @ ws_ifEqd (Lsyl Teqeq1 (Lsyl anr anl)) (ws_prEqd (La1i mEqId) anr)
				(Lmpd anr @ Lmpd (Lsyl ws_sndEq (Lsyl anr anl)) @ Lmpd (Lsyl ws_fstEq (Lsyl anr anl)) @ Lsyl
					ws_restoreEq (Lsyl anl anl))))
		(theorem F ws_zeroNeOne () #"~ mz = ms mz"
			'(mt Teqcom (pPeano1 pZeroNat)))
		(theorem F ws_hdOf ((P X L class)) #"P = ws_cons X L -> ws_fst P = X"
			'(mEqTrd ws_fstEq (La1i ws_fstPr)))
		(theorem F ws_tlOf ((P X L class)) #"P = ws_cons X L -> ws_snd P = L"
			'(mEqTrd ws_sndEq (La1i ws_sndPr)))
		(theorem F ws_lKindOf ((X Kd N Bo Ou Af class)) #"X = ws_label Kd N Bo Ou Af -> ws_lKind X = Kd"
			'(mEqTrd ws_fstEq (La1i ws_fstPr)))
		(theorem F ws_lNOf ((X Kd N Bo Ou Af class)) #"X = ws_label Kd N Bo Ou Af -> ws_lN X = N"
			'(mEqTrd (Lsyl ws_fstEq ws_sndEq) (La1i ws_fst1)))
		(theorem F ws_lBodyOf ((X Kd N Bo Ou Af class)) #"X = ws_label Kd N Bo Ou Af -> ws_lBody X = Bo"
			'(mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq ws_sndEq) (La1i ws_fst2)))
		(theorem F ws_lOuterOf ((X Kd N Bo Ou Af class)) #"X = ws_label Kd N Bo Ou Af -> ws_lOuter X = Ou"
			'(mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ws_sndEq) (La1i ws_fst3)))
		(theorem F ws_lAfterOf ((X Kd N Bo Ou Af class)) #"X = ws_label Kd N Bo Ou Af -> ws_lAfter X = Af"
			'(mEqTrd (Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ws_sndEq) (La1i ws_snd4)))
		(theorem F ws_lOuterEq ((X Y class)) #"X = Y -> ws_lOuter X = ws_lOuter Y"
			'(Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ws_sndEq))
		(theorem F ws_predAt ((D class) (x set) (bound d set))
			#"x ec. ws_pred D <-> E. d (finiteNat d /\ D = ms d /\ x es. d)"
			'(!! mBeta aux1 @ exeqd @ aneq2d elemEq))
		(theorem F pub ws_predS ((D class)) #"pNat D -> ws_pred (ms D) = D"
			'(Lsyl (bi2i df_cleq) @ !! iald x @ ibid
				(syl5 (bi1i ws_predAt) @ Lcom12 @ !! eex d @ Lcom12 @ exp @ mpbird
					(Lsyl bCEval @ mpbid (sylc pPeano2 anl (Lsyl bNatCv (Lsyl anll anr))) (Lsyl anlr anr))
					(Lsyl (bi2i mMember) anrr))
				(exp @ !! opsUseNat e anl @ Lsyl (bi2i ws_predAt) @ Lsyl (!! iex e) @ iand
					(iand anrl (Lsyl Tsuceq (Lsyl Teqcom anrr)))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anrr) (Lsyl anr anl)))))
		(theorem F ws_fNOf ((X N Re Ou Vs Ls U class)) #"X = ws_frame N Re Ou Vs Ls U -> ws_fN X = N"
			'(mEqTrd ws_fstEq (La1i ws_fstPr)))
		(theorem F ws_fResumeOf ((X N Re Ou Vs Ls U class))
			#"X = ws_frame N Re Ou Vs Ls U -> ws_fResume X = Re"
			'(mEqTrd (Lsyl ws_fstEq ws_sndEq) (La1i ws_fst1)))
		(theorem F ws_fOuterOf ((X N Re Ou Vs Ls U class)) #"X = ws_frame N Re Ou Vs Ls U -> ws_fOuter X = Ou"
			'(mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq ws_sndEq) (La1i ws_fst2)))
		(theorem F ws_fVarsOf ((X N Re Ou Vs Ls U class)) #"X = ws_frame N Re Ou Vs Ls U -> ws_fVars X = Vs"
			'(mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ws_sndEq) (La1i ws_fst3)))
		(theorem F ws_fLabelsOf ((X N Re Ou Vs Ls U class))
			#"X = ws_frame N Re Ou Vs Ls U -> ws_fLabels X = Ls"
			'(mEqTrd (Lsyl ws_fstEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ws_sndEq) (La1i ws_fst4)))
		(theorem F ws_fUsedOf ((X N Re Ou Vs Ls U class)) #"X = ws_frame N Re Ou Vs Ls U -> ws_fUsed X = U"
			'(mEqTrd (Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq @ Lsyl ws_sndEq ws_sndEq) (La1i ws_snd5)))
		(theorem F pub ws_ruleBlock ((O Rs Body R K V L F U Mem class))
			#"ws_cBlock (ws_run (ws_cons (ws_inst O (ws_pr Rs Body)) R) K V L F U Mem) = ws_run Body bytes_empty V (ws_cons (ws_label mz (ws_len Rs) Body K R) L) F U Mem"
			'(ws_runEq (mEqTr (ws_sndEq ws_getImmR) ws_sndPr) mEqId ws_getVars
				(ws_prEq
					(ws_labelEq mEqId (ws_lenEq (mEqTr (ws_fstEq ws_getImmR) ws_fstPr))
						(mEqTr (ws_sndEq ws_getImmR) ws_sndPr) ws_getStack ws_getRestR) ws_getLabels)
				ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_ruleLoop ((O Rs Body R K V L F U Mem class))
			#"ws_cLoop (ws_run (ws_cons (ws_inst O (ws_pr Rs Body)) R) K V L F U Mem) = ws_run Body bytes_empty V (ws_cons (ws_label (ms mz) (ws_len Rs) Body K R) L) F U Mem"
			'(ws_runEq (mEqTr (ws_sndEq ws_getImmR) ws_sndPr) mEqId ws_getVars
				(ws_prEq
					(ws_labelEq mEqId (ws_lenEq (mEqTr (ws_fstEq ws_getImmR) ws_fstPr))
						(mEqTr (ws_sndEq ws_getImmR) ws_sndPr) ws_getStack ws_getRestR) ws_getLabels)
				ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_ruleBrBlock ((O R K V N Bo Ou Af L F U Mem class) (h #"ws_le N (ws_len K)"))
			#"ws_cBr (ws_run (ws_cons (ws_inst O mz) R) K V (ws_cons (ws_label mz N Bo Ou Af) L) F U Mem) = ws_run Af (ws_app (seq_take K N) Ou) V L F U Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_getLabels) ws_prNe)) @ mEqTr (ws_ifT ws_getImmR) @ mEqTr
				(ws_ifF (mtbir (Teqeq1 (ws_lKindOf (ws_hdOf ws_getLabels))) ws_zeroNeOne)) @ mEqTr
				(ws_ifT (mpbir (ws_leCong (ws_lNOf (ws_hdOf ws_getLabels)) (ws_lenEq ws_getStack)) h)) @
				ws_runEq (ws_lAfterOf (ws_hdOf ws_getLabels))
				(ws_appEq (ws_takeEq ws_getStack (ws_lNOf (ws_hdOf ws_getLabels)))
					(ws_lOuterOf (ws_hdOf ws_getLabels))) ws_getVars (ws_tlOf ws_getLabels) ws_getFrames
				ws_getUsed ws_getMem))
		(theorem F pub ws_ruleBrLoop ((O R K V N Bo Ou Af L F U Mem class))
			#"ws_cBr (ws_run (ws_cons (ws_inst O mz) R) K V (ws_cons (ws_label (ms mz) N Bo Ou Af) L) F U Mem) = ws_run Bo bytes_empty V (ws_cons (ws_label (ms mz) N Bo Ou Af) L) F U Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_getLabels) ws_prNe)) @ mEqTr (ws_ifT ws_getImmR) @ mEqTr
				(ws_ifT (ws_lKindOf (ws_hdOf ws_getLabels))) @ ws_runEq (ws_lBodyOf (ws_hdOf ws_getLabels))
				mEqId ws_getVars ws_getLabels ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_ruleBrBubble ((O D R K V X L F U Mem class) (h #"pNat D"))
			#"ws_cBr (ws_run (ws_cons (ws_inst O (ms D)) R) K V (ws_cons X L) F U Mem) = ws_run (ws_cons (ws_inst ws_tBr D) mz) (ws_app K (ws_lOuter X)) V L F U Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_getLabels) ws_prNe)) @ mEqTr
				(ws_ifF (mtbir (Teqeq1 ws_getImmR) (pPeano1 h))) @ ws_runEq
				(ws_prEq (ws_prEq mEqId (mEqTr (ws_predEq ws_getImmR) (ws_predS h))) mEqId)
				(ws_appEq ws_getStack (ws_lOuterEq (ws_hdOf ws_getLabels))) ws_getVars (ws_tlOf ws_getLabels)
				ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_ruleBrImplicit ((O R K V F U Mem class))
			#"ws_cBr (ws_run (ws_cons (ws_inst O mz) R) K V mz F U Mem) = ws_return K F Mem"
			'(mEqTr (ws_ifT ws_getLabels) @ mEqTr (ws_ifT ws_getImmR)
				(ws_returnEq ws_getStack ws_getFrames ws_getMem)))
		(theorem F pub ws_ruleBrTooDeep ((O D R K V F U Mem class) (h #"pNat D"))
			#"ws_cBr (ws_run (ws_cons (ws_inst O (ms D)) R) K V mz F U Mem) = ws_bad Mem"
			'(mEqTr (ws_ifT ws_getLabels) @ mEqTr (ws_ifF (mtbir (Teqeq1 ws_getImmR) (pPeano1 h)))
				(ws_prEq mEqId ws_getMem)))
		(theorem F pub ws_ruleBrIfZero ((O I R K V L F U Mem N class) (hk #"seq_of K N seq_univ"))
			#"ws_cBrIf (ws_run (ws_cons (ws_inst O I) R) (seq_cons mz K) V L F U Mem) = ws_run R K V L F U Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_getStack) (ws_consNe (ws_natSet pZeroNat)))) @ mEqTr
				(ws_ifT (ws_stkV0One (ws_natSet pZeroNat) hk)) @ ws_runEq ws_getRestR (ws_stkPop1 hk)
				ws_getVars ws_getLabels ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_ruleBrIfNonzero
			((O I R C K V L F U Mem N class) (hc #"ws_isSet C") (hn #"~ C = mz") (hk #"seq_of K N seq_univ"))
			#"ws_cBrIf (ws_run (ws_cons (ws_inst O I) R) (seq_cons C K) V L F U Mem) = ws_run (ws_cons (ws_inst ws_tBr I) R) K V L F U Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_getStack) (ws_consNe hc))) @ mEqTr
				(ws_ifF (mtbir (Teqeq1 (ws_stkV0One hc hk)) hn)) @ ws_runEq
				(ws_prEq (ws_prEq mEqId ws_getImmR) ws_getRestR) (ws_stkPop1 hk) ws_getVars ws_getLabels
				ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_costFunc ((Ps Rs Vs Body Pk class))
			#"ws_cost (ws_func Ps Rs Vs Body Pk) = pAdd (pAdd (pAdd (ws_len Ps) (ws_len Vs)) Pk) (ms (ms mz))"
			'(pAddEq (pAddEq (pAddEq (ws_lenEq ws_getParams) (ws_lenEq ws_getLocals)) ws_getPeak) mEqId))
		(theorem F pub ws_ruleCallMissing ((M B O I R K V L F U Mem class) (h #"ws_at (ws_funcs M) I = mz"))
			#"ws_cCall M B (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_bad Mem"
			'(mEqTr (ws_ifT (mEqTr (ws_atEq mEqId ws_getImmR) h)) (ws_prEq mEqId ws_getMem)))
		(theorem F pub ws_ruleCall
			((M B O I R K V L F U Mem Ps Rs Vs Body Pk class)
				(hf #"ws_at (ws_funcs M) I = ws_func Ps Rs Vs Body Pk") (hp #"ws_le (ws_len Ps) (ws_len K)")
				(hb #"ws_le (pAdd U (ws_cost (ws_func Ps Rs Vs Body Pk))) B"))
			#"ws_cCall M B (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_run Body bytes_empty (ws_app (ws_rev (seq_take K (ws_len Ps))) (seq_rep mz (ws_len Vs))) mz (ws_cons (ws_frame (ws_len Rs) R (seq_drop K (ws_len Ps)) V L U) F) (pAdd U (ws_cost (ws_func Ps Rs Vs Body Pk))) Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 (mEqTr (ws_atEq mEqId ws_getImmR) hf)) ws_prNe)) @ mEqTr
				(ws_ifT
					(mpbir
						(ws_leCong
							(ws_lenEq (mEqTr (ws_fstEq (mEqTr (ws_atEq mEqId ws_getImmR) hf)) ws_getParams))
							(ws_lenEq ws_getStack)) hp)) @ mEqTr
				(ws_ifT
					(mpbir
						(ws_leCong (pAddEq ws_getUsed (ws_costEq (mEqTr (ws_atEq mEqId ws_getImmR) hf))) mEqId)
						hb)) @ ws_runEq
				(mEqTr (ws_fstEq @ ws_sndEq @ ws_sndEq @ ws_sndEq (mEqTr (ws_atEq mEqId ws_getImmR) hf))
					ws_getBody) mEqId
				(ws_appEq
					(ws_revEq
						(ws_takeEq ws_getStack
							(ws_lenEq (mEqTr (ws_fstEq (mEqTr (ws_atEq mEqId ws_getImmR) hf)) ws_getParams))))
					(ws_repEq
						(ws_lenEq
							(mEqTr (ws_fstEq @ ws_sndEq @ ws_sndEq (mEqTr (ws_atEq mEqId ws_getImmR) hf))
								ws_getLocals)))) mEqId
				(ws_prEq
					(ws_frameEq
						(ws_lenEq
							(mEqTr (ws_fstEq @ ws_sndEq (mEqTr (ws_atEq mEqId ws_getImmR) hf)) ws_getResults))
						ws_getRestR
						(ws_dropEq ws_getStack
							(ws_lenEq (mEqTr (ws_fstEq (mEqTr (ws_atEq mEqId ws_getImmR) hf)) ws_getParams)))
						ws_getVars ws_getLabels ws_getUsed) ws_getFrames)
				(pAddEq ws_getUsed (ws_costEq (mEqTr (ws_atEq mEqId ws_getImmR) hf))) ws_getMem))
		(theorem F pub ws_ruleCallBudget
			((M B O I R K V L F U Mem Ps Rs Vs Body Pk class)
				(hf #"ws_at (ws_funcs M) I = ws_func Ps Rs Vs Body Pk") (hp #"ws_le (ws_len Ps) (ws_len K)")
				(hb #"~ ws_le (pAdd U (ws_cost (ws_func Ps Rs Vs Body Pk))) B"))
			#"ws_cCall M B (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_budget Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 (mEqTr (ws_atEq mEqId ws_getImmR) hf)) ws_prNe)) @ mEqTr
				(ws_ifT
					(mpbir
						(ws_leCong
							(ws_lenEq (mEqTr (ws_fstEq (mEqTr (ws_atEq mEqId ws_getImmR) hf)) ws_getParams))
							(ws_lenEq ws_getStack)) hp)) @ mEqTr
				(ws_ifF
					(mtbir
						(ws_leCong (pAddEq ws_getUsed (ws_costEq (mEqTr (ws_atEq mEqId ws_getImmR) hf))) mEqId)
						hb)) (ws_prEq mEqId ws_getMem)))
		(theorem F pub ws_ruleCallShort
			((M B O I R K V L F U Mem Ps Rs Vs Body Pk class)
				(hf #"ws_at (ws_funcs M) I = ws_func Ps Rs Vs Body Pk") (hp #"~ ws_le (ws_len Ps) (ws_len K)"))
			#"ws_cCall M B (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_bad Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 (mEqTr (ws_atEq mEqId ws_getImmR) hf)) ws_prNe)) @ mEqTr
				(ws_ifF
					(mtbir
						(ws_leCong
							(ws_lenEq (mEqTr (ws_fstEq (mEqTr (ws_atEq mEqId ws_getImmR) hf)) ws_getParams))
							(ws_lenEq ws_getStack)) hp)) (ws_prEq mEqId ws_getMem)))
		(theorem F pub ws_ruleReturnFrame ((K N Re Ou Vs Ls U Fs Mem class) (h #"ws_le N (ws_len K)"))
			#"ws_return K (ws_cons (ws_frame N Re Ou Vs Ls U) Fs) Mem = ws_run Re (ws_app (seq_take K N) Ou) Vs Ls Fs U Mem"
			'(mEqTr (ws_ifF ws_prNe) @ mEqTr (ws_ifT (mpbir (ws_leCong (ws_fNOf ws_fstPr) mEqId) h)) @
				ws_runEq (ws_fResumeOf ws_fstPr)
				(ws_appEq (ws_takeEq mEqId (ws_fNOf ws_fstPr)) (ws_fOuterOf ws_fstPr)) (ws_fVarsOf ws_fstPr)
				(ws_fLabelsOf ws_fstPr) ws_sndPr (ws_fUsedOf ws_fstPr) mEqId))
		(theorem F pub ws_ruleReturnNone ((K Mem class)) #"ws_return K mz Mem = ws_bad Mem"
			'(ws_ifT mEqId))
		(theorem F pub ws_ruleRetTop ((O I R K V F U Mem class))
			#"ws_cRet (ws_run (ws_cons (ws_inst O I) R) K V mz F U Mem) = ws_return K F Mem"
			'(mEqTr (ws_ifT ws_getLabels) (ws_returnEq ws_getStack ws_getFrames ws_getMem)))
		(theorem F pub ws_ruleRetBubble ((O I R K V X L F U Mem class))
			#"ws_cRet (ws_run (ws_cons (ws_inst O I) R) K V (ws_cons X L) F U Mem) = ws_run (ws_cons (ws_inst ws_tRet mz) mz) (ws_app K (ws_lOuter X)) V L F U Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_getLabels) ws_prNe))
				(ws_runEq mEqId (ws_appEq ws_getStack (ws_lOuterEq (ws_hdOf ws_getLabels))) ws_getVars
					(ws_tlOf ws_getLabels) ws_getFrames ws_getUsed ws_getMem)))
		(theorem F pub ws_ruleEndRoot ((C K V U Mem class))
			#"ws_cEnd (ws_run C K V mz mz U Mem) = ws_ok K Mem"
			'(mEqTr (ws_ifT ws_getLabels) @ mEqTr (ws_ifT ws_getFrames)
				(ws_prEq mEqId (ws_prEq ws_getStack ws_getMem))))
		(theorem F pub ws_ruleEndBlock ((C K V Kd N Bo Ou Af L F U Mem class) (h #"ws_len K = N"))
			#"ws_cEnd (ws_run C K V (ws_cons (ws_label Kd N Bo Ou Af) L) F U Mem) = ws_run Af (ws_app K Ou) V L F U Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_getLabels) ws_prNe)) @ mEqTr
				(ws_ifT
					(mpbir (bitr (Teqeq1 (ws_lenEq ws_getStack)) (Teqeq2 (ws_lNOf (ws_hdOf ws_getLabels)))) h))
				@ ws_runEq (ws_lAfterOf (ws_hdOf ws_getLabels))
				(ws_appEq ws_getStack (ws_lOuterOf (ws_hdOf ws_getLabels))) ws_getVars (ws_tlOf ws_getLabels)
				ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_ruleEndFrame ((C K V N Re Ou Vs Ls U2 Fs U Mem class) (h #"ws_len K = N"))
			#"ws_cEnd (ws_run C K V mz (ws_cons (ws_frame N Re Ou Vs Ls U2) Fs) U Mem) = ws_return K (ws_cons (ws_frame N Re Ou Vs Ls U2) Fs) Mem"
			'(mEqTr (ws_ifT ws_getLabels) @ mEqTr (ws_ifF (mtbir (Teqeq1 ws_getFrames) ws_prNe)) @ mEqTr
				(ws_ifT
					(mpbir (bitr (Teqeq1 (ws_lenEq ws_getStack)) (Teqeq2 (ws_fNOf (ws_hdOf ws_getFrames)))) h))
				(ws_returnEq ws_getStack ws_getFrames ws_getMem)))))
