# Transpiled once from R2.2-zf.2a/example/trace.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended example trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended example states) F) model/wasm/extended/example/states:)
		(only (model wasm core cong) ws-cc ws-cw)
		(only (model wasm extended example states) ws-natp ws-seqp ws-setp))
	(export F ws-path ws-pathR)
	(begin
		(define F (unit "model/wasm/extended/example/trace"))
		(import-unit F model/wasm/extended/example/states:F)
		(theorem F ws_n4Nat () #"pNat ws_n4"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-natp '(ws_n4)) (lambda (%v1) (mm1-refine %v1))) mm1-refine-value))))
		(theorem F ws_n8Nat () #"pNat ws_n8"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-natp '(ws_n8)) (lambda (%v2) (mm1-refine %v2))) mm1-refine-value))))
		(theorem F ws_xFuncSet () #"ws_isSet ws_xFunc"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-setp '(ws_xFunc)) (lambda (%v3) (mm1-refine %v3)))
						mm1-refine-value))))
		(theorem F ws_xI32Seq () #"seq_of ws_xI32 (ms mz) seq_univ"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-seqp '(ws_xI32)) (lambda (%v4) (mm1-refine %v4))) mm1-refine-value))))
		(theorem F ws_xOneSeq ((A class) (h #"ws_isSet A"))
			#"seq_of (seq_cons A bytes_empty) (ms mz) seq_univ"
			'(ws_consSeq (ws_univ h) (! seq_emptySeq seq_univ)))
		(theorem F ws_n4n4 () #"pAdd ws_n4 ws_n4 = ws_n8"
			'(mEqTr (pAddS ws_n4Nat (pSuccNat @ pSuccNat @ pSuccNat pZeroNat)) @ Tsuceq @ mEqTr
				(pAddS ws_n4Nat (pSuccNat @ pSuccNat pZeroNat)) @ Tsuceq @ mEqTr
				(pAddS ws_n4Nat (pSuccNat pZeroNat)) @ Tsuceq @ mEqTr (pAddS ws_n4Nat pZeroNat) @ Tsuceq
				(pAdd0 ws_n4Nat)))
		(theorem F ws_n7Nat () #"pNat ws_n7"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-natp '(ws_n7)) (lambda (%v5) (mm1-refine %v5))) mm1-refine-value))))
		(theorem F ws_leS ((A B class) (a #"pNat A") (h #"ws_le A B") (n #"pNat B")) #"ws_le A (ms B)"
			'(ordTrans a h (ordLtSuccSelf (pSuccNat n))))
		(theorem F ws_one1 ((A class) (h #"ws_isSet A")) #"ws_le (ms mz) (ws_len (seq_cons A bytes_empty))"
			'(mpbir (ws_leCong mEqId (ws_lenOf (ws_xOneSeq h))) (ordLtSuccSelf (pSuccNat pZeroNat))))
		(theorem F pub ws_xCost () #"ws_cost ws_xFunc = ws_n4"
			'(mEqTr ws_costFunc @ mEqTr
				(pAddEq (pAddEq (pAddEq (ws_lenOf ws_xI32Seq) ws_lenEmpty) mEqId) mEqId) @ mEqTr
				(pAddEq
					(mEqTr (pAddEq (pAdd0 (pSuccNat pZeroNat)) mEqId)
						(mEqTr (pAddS (pSuccNat pZeroNat) pZeroNat) (Tsuceq (pAdd0 (pSuccNat pZeroNat)))))
					mEqId)
				(mEqTr (pAddS (pSuccNat @ pSuccNat pZeroNat) (pSuccNat pZeroNat)) @ Tsuceq @ mEqTr
					(pAddS (pSuccNat @ pSuccNat pZeroNat) pZeroNat)
					(Tsuceq (pAdd0 (pSuccNat @ pSuccNat pZeroNat))))))
		(theorem F pub ws_xModF () #"ws_at (ws_funcs ws_xMod) mz = ws_xFunc"
			'(mEqTr (ws_atEq ws_getFuncs mEqId) (ws_atCons0 ws_xFuncSet (! seq_emptySeq seq_univ))))
		# Call of `f` with argument `A`: locals `[A]`, frame of one result, 4 slots
		(theorem F ws_xEntry ((A U R V L F Mem class) (ha #"ws_isSet A"))
			#"ws_run ws_xBody bytes_empty (ws_app (ws_rev (seq_take (seq_cons A bytes_empty) (ws_len ws_xI32))) (seq_rep mz (ws_len bytes_empty))) mz (ws_cons (ws_frame (ws_len ws_xI32) R (seq_drop (seq_cons A bytes_empty) (ws_len ws_xI32)) V L U) F) (pAdd U (ws_cost (ws_func ws_xI32 ws_xI32 bytes_empty ws_xBody (ms mz)))) Mem = ws_run ws_xBody bytes_empty (seq_cons A bytes_empty) mz (ws_cons (ws_frame (ms mz) R bytes_empty V L U) F) (pAdd U ws_n4) Mem"
			'(ws_runEq mEqId mEqId
				(mEqTr
					(ws_appEq
						(mEqTr
							(ws_revEq
								(mEqTr (ws_takeEq mEqId (ws_lenOf ws_xI32Seq)) (ws_takeAll (ws_xOneSeq ha))))
							(ws_revOne ha)) (mEqTr (ws_repEq ws_lenEmpty) ws_repZero))
					(ws_appEmptyR (ws_xOneSeq ha))) mEqId
				(ws_prEq
					(ws_frameEq (ws_lenOf ws_xI32Seq) mEqId
						(mEqTr (ws_dropEq mEqId (ws_lenOf ws_xI32Seq)) (ws_dropAll (ws_xOneSeq ha))) mEqId
						mEqId mEqId) mEqId) (pAddEq mEqId ws_xCost) mEqId))
		# The 15 actual `ws_next` edges of `f(1)`; the call at step 7 depends on the budget
		(theorem F ws_xE1 ((B class) (hb #"ws_le ws_n4 B")) #"ws_next ws_xMod B ws_xStart = ws_x1"
			'(mEqTr (ws_doCall ws_runLive ws_getCode) @ mEqTr
				(ws_ruleCall ws_xModF
					(mpbir
						(ws_leCong (ws_lenOf ws_xI32Seq)
							(ws_lenOf (ws_xOneSeq (ws_natSet (pSuccNat pZeroNat)))))
						(ordLtSuccSelf (pSuccNat pZeroNat)))
					(mpbir (ws_leCong (mEqTr (pAddEq mEqId ws_xCost) (Dadd01 (La1i ws_n4Nat) tru)) mEqId) hb))
				@ mEqTr (ws_xEntry (ws_natSet (pSuccNat pZeroNat)))
				(ws_runEq mEqId mEqId mEqId mEqId mEqId (Dadd01 (La1i ws_n4Nat) tru) mEqId)))
		(theorem F ws_xE2 ((B class)) #"ws_next ws_xMod B ws_x1 = ws_x2"
			'(mEqTr (ws_doBlock ws_runLive ws_getCode) @ mEqTr (ws_ruleBlock0 (! seq_emptySeq seq_univ)) @
				ws_runEq mEqId mEqId mEqId (ws_prEq (ws_labelEq mEqId ws_lenEmpty mEqId mEqId mEqId) mEqId)
				mEqId mEqId mEqId))
		(theorem F ws_xE3 ((B class)) #"ws_next ws_xMod B ws_x2 = ws_x3"
			'(mEqTr (ws_doGet ws_runLive ws_getCode) @ mEqTr ws_ruleGet @ ws_runEq mEqId
				(seq_consCongX (ws_atCons0 (ws_natSet (pSuccNat pZeroNat)) (! seq_emptySeq seq_univ))) mEqId
				mEqId mEqId mEqId mEqId))
		(theorem F ws_xE4 ((B class)) #"ws_next ws_xMod B ws_x3 = ws_x4"
			'(mEqTr (ws_doBrIf ws_runLive ws_getCode)
				(ws_ruleBrIfNonzero (ws_natSet (pSuccNat pZeroNat)) (pPeano1 pZeroNat)
					(! seq_emptySeq seq_univ))))
		(theorem F ws_xE5 ((B class)) #"ws_next ws_xMod B ws_x4 = ws_x5"
			'(mEqTr (ws_doBr ws_runLive ws_getCode) @ mEqTr
				(ws_ruleBrBlock (mpbir (ws_leCong mEqId ws_lenEmpty) (ordLtSuccSelf pZeroNat))) @ ws_runEq
				mEqId (mEqTr (ws_appEq ws_takeZero mEqId) (ws_appEmptyR (! seq_emptySeq seq_univ))) mEqId
				mEqId mEqId mEqId mEqId))
		(theorem F ws_xE6 ((B class)) #"ws_next ws_xMod B ws_x5 = ws_x6"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		(theorem F ws_xE7 ((B class) (hb #"ws_le ws_n8 B")) #"ws_next ws_xMod B ws_x6 = ws_x7"
			'(mEqTr (ws_doCall ws_runLive ws_getCode) @ mEqTr
				(ws_ruleCall ws_xModF
					(mpbir (ws_leCong (ws_lenOf ws_xI32Seq) (ws_lenOf (ws_xOneSeq (ws_natSet pZeroNat))))
						(ordLtSuccSelf (pSuccNat pZeroNat)))
					(mpbir (ws_leCong (mEqTr (pAddEq mEqId ws_xCost) ws_n4n4) mEqId) hb)) @ mEqTr
				(ws_xEntry (ws_natSet pZeroNat)) (ws_runEq mEqId mEqId mEqId mEqId mEqId ws_n4n4 mEqId)))
		(theorem F ws_xE7Trap ((B class) (hb #"~ ws_le ws_n8 B"))
			#"ws_next ws_xMod B ws_x6 = ws_budget ws_xMem"
			'(mEqTr (ws_doCall ws_runLive ws_getCode)
				(ws_ruleCallBudget ws_xModF
					(mpbir (ws_leCong (ws_lenOf ws_xI32Seq) (ws_lenOf (ws_xOneSeq (ws_natSet pZeroNat))))
						(ordLtSuccSelf (pSuccNat pZeroNat)))
					(mtbir (ws_leCong (mEqTr (pAddEq mEqId ws_xCost) ws_n4n4) mEqId) hb))))
		(theorem F ws_xE8 ((B class)) #"ws_next ws_xMod B ws_x7 = ws_x8"
			'(mEqTr (ws_doBlock ws_runLive ws_getCode) @ mEqTr (ws_ruleBlock0 (! seq_emptySeq seq_univ)) @
				ws_runEq mEqId mEqId mEqId (ws_prEq (ws_labelEq mEqId ws_lenEmpty mEqId mEqId mEqId) mEqId)
				mEqId mEqId mEqId))
		(theorem F ws_xE9 ((B class)) #"ws_next ws_xMod B ws_x8 = ws_x9"
			'(mEqTr (ws_doGet ws_runLive ws_getCode) @ mEqTr ws_ruleGet @ ws_runEq mEqId
				(seq_consCongX (ws_atCons0 (ws_natSet pZeroNat) (! seq_emptySeq seq_univ))) mEqId mEqId mEqId
				mEqId mEqId))
		(theorem F ws_xE10 ((B class)) #"ws_next ws_xMod B ws_x9 = ws_x10"
			'(mEqTr (ws_doBrIf ws_runLive ws_getCode) (ws_ruleBrIfZero (! seq_emptySeq seq_univ))))
		(theorem F ws_xE11 ((B class)) #"ws_next ws_xMod B ws_x10 = ws_x11"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		(theorem F ws_xE12 ((B class)) #"ws_next ws_xMod B ws_x11 = ws_x12"
			'(mEqTr (ws_doRet ws_runLive ws_getCode) @ mEqTr ws_ruleRetBubble @ ws_runEq mEqId
				(mEqTr (ws_appEq mEqId (ws_lOuterOf mEqId)) (ws_appEmptyR (ws_xOneSeq (ws_natSet ws_n7Nat))))
				mEqId mEqId mEqId mEqId mEqId))
		(theorem F ws_xE13 ((B class)) #"ws_next ws_xMod B ws_x12 = ws_x13"
			'(mEqTr (ws_doRet ws_runLive ws_getCode) @ mEqTr ws_ruleRetTop @ mEqTr
				(ws_ruleReturnFrame (ws_one1 (ws_natSet ws_n7Nat))) @ ws_runEq mEqId
				(mEqTr (ws_appEq (ws_takeAll (ws_xOneSeq (ws_natSet ws_n7Nat))) mEqId)
					(ws_appEmptyR (ws_xOneSeq (ws_natSet ws_n7Nat)))) mEqId mEqId mEqId mEqId mEqId))
		(theorem F ws_xE14 ((B class)) #"ws_next ws_xMod B ws_x13 = ws_x14"
			'(mEqTr (ws_doRet ws_runLive ws_getCode) @ mEqTr ws_ruleRetTop @ mEqTr
				(ws_ruleReturnFrame (ws_one1 (ws_natSet ws_n7Nat))) @ ws_runEq mEqId
				(mEqTr (ws_appEq (ws_takeAll (ws_xOneSeq (ws_natSet ws_n7Nat))) mEqId)
					(ws_appEmptyR (ws_xOneSeq (ws_natSet ws_n7Nat)))) mEqId mEqId mEqId mEqId mEqId))
		(theorem F ws_xE15 ((B class)) #"ws_next ws_xMod B ws_x14 = ws_ok ws_xSevenS ws_xMem"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot))
		(define-values (ws-path ws-pathR)
			(letrec
				((ws-path
						(lambda (m b start es ts)
							(mm1-lazy
								(tac-bind (tac-bind (ws-setp start) (lambda (%v8) (tac-return (list 'ws_stepsRefl %v8)))) (lambda (%v9) (ws-pathR %v9 es ts))))))
					(ws-pathR
						(lambda (acc es ts)
							(mm1-lazy
								(if (null? es) (tac-return acc) (tac-bind (tac-bind (ws-setp (car ts)) (lambda (%v12) (tac-return (list 'ws_stepsNext acc (list 'ws_runEdge (car es)) %v12)))) (lambda (%v13) (ws-pathR %v13 (cdr es) (cdr ts)))))))))
				(values ws-path ws-pathR)))
		(theorem F ws_n4le7 () #"ws_le ws_n4 ws_n7"
			'(ws_leS ws_n4Nat
				(ws_leS ws_n4Nat (ws_leS ws_n4Nat (ordLtSuccSelf ws_n4Nat) ws_n4Nat) (pSuccNat ws_n4Nat))
				(pSuccNat @ pSuccNat ws_n4Nat)))
		(theorem F ws_n4le8 () #"ws_le ws_n4 ws_n8"
			'(ws_leS ws_n4Nat ws_n4le7 ws_n7Nat))
		(theorem F ws_n8le8 () #"ws_le ws_n8 ws_n8"
			'(ordLtSuccSelf ws_n8Nat))
		(theorem F ws_n8nle7 () #"~ ws_le ws_n8 ws_n7"
			'(ordIrrefl ws_n8Nat))
		# Common prefix up to the recursive call, including the taken `br_if`, for both budgets
		(theorem F ws_xPrefix ((B class) (hb #"ws_le ws_n4 B"))
			#"ws_steps ws_xMod B (ms (ms (ms (ms (ms (ms mz)))))) ws_xStart ws_x6"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(ws-path 'ws_xMod 'B '(ws_xStart)
								'((ws_xE1 hb) ws_xE2 ws_xE3 ws_xE4 ws_xE5 ws_xE6)
								'((ws_x1) (ws_x2) (ws_x3) (ws_x4) (ws_x5) (ws_x6)))
							(lambda (%v14) (mm1-refine %v14))) mm1-refine-value))))
		(theorem F pub ws_xPrefix8 ()
			#"ws_steps ws_xMod ws_n8 (ms (ms (ms (ms (ms (ms mz)))))) ws_xStart ws_x6"
			'(ws_xPrefix ws_n4le8))
		(theorem F pub ws_xPrefix7 ()
			#"ws_steps ws_xMod ws_n7 (ms (ms (ms (ms (ms (ms mz)))))) ws_xStart ws_x6"
			'(ws_xPrefix ws_n4le7))
		(theorem F pub ws_xExactCall () #"ws_step ws_xMod ws_n8 ws_x6 ws_x7"
			'(ws_runEdge (ws_xE7 ws_n8le8)))
		(theorem F pub ws_xFailedCall () #"ws_step ws_xMod ws_n7 ws_x6 (ws_budget ws_xMem)"
			'(ws_runEdge (ws_xE7Trap ws_n8nle7)))
		# 15 live edges at the exact boundary, 7 at one slot below; no terminal stutter
		(theorem F pub ws_xHighSteps () #"ws_steps ws_xMod ws_n8 ws_n15 ws_xStart (ws_ok ws_xSevenS ws_xMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(ws-pathR 'ws_xPrefix8
								'((ws_xE7 ws_n8le8) ws_xE8 ws_xE9 ws_xE10 ws_xE11 ws_xE12 ws_xE13 ws_xE14 ws_xE15)
								'((ws_x7) (ws_x8) (ws_x9) (ws_x10) (ws_x11) (ws_x12) (ws_x13) (ws_x14) (ws_ok (ws_xSevenS) (ws_xMem))))
							(lambda (%v15) (mm1-refine %v15))) mm1-refine-value))))
		(theorem F pub ws_xLowSteps () #"ws_steps ws_xMod ws_n7 ws_n7 ws_xStart (ws_budget ws_xMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (ws-setp '(ws_budget (ws_xMem)))
								(lambda (%v16) (tac-return (list 'ws_stepsNext 'ws_xPrefix7 'ws_xFailedCall %v16))))
							(lambda (%v17) (mm1-refine %v17))) mm1-refine-value))))
		(theorem F pub ws_xHighReach () #"ws_reach ws_xMod ws_n8 ws_xStart (ws_ok ws_xSevenS ws_xMem)"
			'(ws_stepsReach ws_xHighSteps))
		(theorem F pub ws_xLowReach () #"ws_reach ws_xMod ws_n7 ws_xStart (ws_budget ws_xMem)"
			'(ws_stepsReach ws_xLowSteps))
		(theorem F pub ws_xHighIter () #"ws_iter ws_xMod ws_n8 ws_n15 ws_xStart (ws_ok ws_xSevenS ws_xMem)"
			'(ws_stepsIter ws_xHighSteps))
		(theorem F pub ws_xLowIter () #"ws_iter ws_xMod ws_n7 ws_n7 ws_xStart (ws_budget ws_xMem)"
			'(ws_stepsIter ws_xLowSteps))
		# 4.4: the module's memory fits, and invocation of export 0 with `[1]` is state 0
		(theorem F ws_imageEqD ((D E Z class)) #"D = E -> ws_image D Z = ws_image E Z"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cc '(ws_image D Z) 'D))))
		(theorem F pub ws_xInvocation () #"ws_invoke ws_xMod ws_xArgs = ws_xStart"
			'(ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId (ws_memoryEq ws_getPages (ws_imageEqD ws_getData))))
		(theorem F pub ws_xFits () #"ws_fits ws_xMod"
			'(mpbir (ws_leCong (mEqTr (ws_lenEq ws_getData) ws_lenEmpty) mEqId)
				(ordNonzero (pSuccNat ws_xSizeNat) (pPeano1 ws_xSizeNat))))
		(theorem F pub ws_xBoot () #"ws_boot ws_xMod ws_xArgs = ws_xStart"
			'(mEqTr (ws_bootAccept ws_xFits) ws_xInvocation))
		(theorem F ws_stepsCongS ((M B K S S2 T class))
			#"S = S2 -> (ws_steps M B K S T <-> ws_steps M B K S2 T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_steps M B K S T) 'S))))))
