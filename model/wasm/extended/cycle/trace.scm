# Transpiled once from R2.2-zf.2a/cycle/trace.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended cycle trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended cycle program) F) model/wasm/extended/cycle/program:)
		(prefix (only (model wasm extended cycle laps) F) model/wasm/extended/cycle/laps:)
		(only (model wasm core cong) ws-cw))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/cycle/trace"))
		(import-unit F model/wasm/extended/cycle/program:F)
		(import-unit F model/wasm/extended/cycle/laps:F)
		(theorem F ws_cyThreeNat () #"pNat (ms (ms (ms mz)))"
			'(pSuccNat ws_twoNat))
		(theorem F ws_cyZeroLen ((X V class) (h #"seq_of X mz V")) #"X = bytes_empty"
			'(mEqTr (Teqcom (ws_dropZero h)) (ws_dropAll h)))
		(theorem F ws_cyRevEmpty () #"ws_rev bytes_empty = bytes_empty"
			'(mEqTr (ws_revEqN mEqId ws_lenEmpty) (ws_cyZeroLen (seq_revSeq (! seq_emptySeq seq_univ)))))
		(theorem F ws_cyNoArgs () #"ws_rev (seq_take bytes_empty (ws_len bytes_empty)) = bytes_empty"
			'(mEqTr (ws_revEq (mEqTr (ws_takeEq mEqId ws_lenEmpty) ws_takeZero)) ws_cyRevEmpty))
		# Callee locals from an empty stack: none for `$a`, one zero for `$b`
		(theorem F ws_cyLocalsA ()
			#"ws_app (ws_rev (seq_take bytes_empty (ws_len bytes_empty))) (seq_rep mz (ws_len bytes_empty)) = bytes_empty"
			'(mEqTr (ws_appEq ws_cyNoArgs (mEqTr (ws_repEq ws_lenEmpty) ws_repZero))
				(ws_appEmptyR (! seq_emptySeq seq_univ))))
		(theorem F ws_cyLocalsB ()
			#"ws_app (ws_rev (seq_take bytes_empty (ws_len bytes_empty))) (seq_rep mz (ws_len (seq_cons mz bytes_empty))) = seq_rep mz (ms mz)"
			'(mEqTr (ws_appEq ws_cyNoArgs (ws_repEq (ws_lenOf ws_cyOneSeq)))
				(ws_appEmptyL (ws_repSeqZ (pSuccNat pZeroNat)))))
		(theorem F ws_cyLe00 () #"ws_le (ws_len bytes_empty) (ws_len bytes_empty)"
			'(mpbir (ws_leCong ws_lenEmpty ws_lenEmpty) (ordLtSuccSelf pZeroNat)))
		(theorem F ws_cyLe23 () #"ws_le (ms (ms mz)) (ms (ms (ms mz)))"
			'(ordTrans ws_twoNat (ordLtSuccSelf ws_twoNat) (ordLtSuccSelf ws_cyThreeNat)))
		# Admission sums: root usage `0` plus the target's cost
		(theorem F ws_cyRootA () #"pAdd mz (ws_cost ws_cyA) = ms (ms mz)"
			'(mEqTr (pAddEq mEqId ws_cyCostA) (Dadd01 (La1i ws_twoNat) tru)))
		(theorem F ws_cyUsedA ()
			#"pAdd (ws_fUsed (ws_frame mz mz bytes_empty bytes_empty mz mz)) (ws_cost ws_cyA) = ms (ms mz)"
			'(mEqTr (pAddEq (ws_fUsedOf mEqId) mEqId) ws_cyRootA))
		(theorem F ws_cyUsedB ()
			#"pAdd (ws_fUsed (ws_frame mz mz bytes_empty bytes_empty mz mz)) (ws_cost ws_cyB) = ms (ms (ms mz))"
			'(mEqTr (pAddEq (ws_fUsedOf mEqId) ws_cyCostB) (Dadd01 (La1i ws_cyThreeNat) tru)))
		# The invocation's `call 0` admits `$a` (cost 2) for every budget `B >= 2` and pushes the root caller frame
		(theorem F pub ws_cyInitCall ((B class) (hb #"ws_le (ms (ms mz)) B"))
			#"ws_next ws_cyM B ws_cyStart = ws_cyAtA"
			'(mEqTr (ws_doCall ws_runLive ws_getCode) @ mEqTr
				(ws_ruleCall ws_cyFuncA ws_cyLe00 (mpbir (ws_leCong ws_cyRootA mEqId) hb)) @ ws_runEq mEqId
				mEqId ws_cyLocalsA mEqId
				(ws_prEq
					(ws_frameEq ws_lenEmpty mEqId
						(mEqTr (ws_dropEq mEqId ws_lenEmpty) (ws_dropZero (! seq_emptySeq seq_univ))) mEqId
						mEqId mEqId) mEqId) ws_cyRootA mEqId))
		# `$a -> $b` at budget 3: saved usage `0 + 3 <= 3` admits at equality; the caller frame stays
		(theorem F pub ws_cyReplaceA () #"ws_next ws_cyM (ms (ms (ms mz))) ws_cyAtA = ws_cyAtB"
			'(mEqTr (ws_doTail ws_runLive ws_getCode) @ mEqTr
				(ws_ruleTail ws_cyFuncB ws_cyLe00
					(mpbir (ws_leCong ws_cyUsedB mEqId) (ordLtSuccSelf ws_cyThreeNat))) @ ws_runEq mEqId mEqId
				ws_cyLocalsB mEqId mEqId ws_cyUsedB mEqId))
		# `$b -> $a` at budget 3: usage drops back to `0 + 2`
		(theorem F pub ws_cyReplaceB () #"ws_next ws_cyM (ms (ms (ms mz))) ws_cyAtB = ws_cyAtA"
			'(mEqTr (ws_doTail ws_runLive ws_getCode) @ mEqTr
				(ws_ruleTail ws_cyFuncA ws_cyLe00 (mpbir (ws_leCong ws_cyUsedA mEqId) ws_cyLe23)) @ ws_runEq
				mEqId mEqId ws_cyLocalsA mEqId mEqId ws_cyUsedA mEqId))
		# `$a -> $b` at budget 2 traps: `0 + 3 > 2`
		(theorem F pub ws_cyOverflow () #"ws_next ws_cyM (ms (ms mz)) ws_cyAtA = ws_budget ws_cyMem"
			'(mEqTr (ws_doTail ws_runLive ws_getCode)
				(ws_ruleTailBudget ws_cyFuncB ws_cyLe00
					(mtbir (ws_leCong ws_cyUsedB mEqId) (ordIrrefl ws_cyThreeNat)))))
		(theorem F pub ws_cyEntry ((B class) (hb #"ws_le (ms (ms mz)) B"))
			#"ws_step ws_cyM B ws_cyStart ws_cyAtA"
			'(ws_runEdge (ws_cyInitCall hb)))
		(theorem F pub ws_cyEntryExact () #"ws_step ws_cyM (ms (ms mz)) ws_cyStart ws_cyAtA"
			'(ws_cyEntry (ordLtSuccSelf ws_twoNat)))
		(theorem F pub ws_cyEdgeAB () #"ws_step ws_cyM (ms (ms (ms mz))) ws_cyAtA ws_cyAtB"
			'(ws_runEdge ws_cyReplaceA))
		(theorem F pub ws_cyEdgeBA () #"ws_step ws_cyM (ms (ms (ms mz))) ws_cyAtB ws_cyAtA"
			'(ws_runEdge ws_cyReplaceB))
		(theorem F pub ws_cyEdgeLow () #"ws_step ws_cyM (ms (ms mz)) ws_cyAtA (ws_budget ws_cyMem)"
			'(ws_runEdge ws_cyOverflow))
		(theorem F ws_cyStepsCongS ((M B K S S2 T class))
			#"S = S2 -> (ws_steps M B K S T <-> ws_steps M B K S2 T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_steps M B K S T) 'S))))
		# One lap returns to the same entire configuration: caller frame, memory, locals, labels, operands, usage 2
		(theorem F pub ws_cyLap () #"ws_steps ws_cyM (ms (ms (ms mz))) (ms (ms mz)) ws_cyAtA ws_cyAtA"
			'(ws_stepsNext (ws_stepsNext (ws_stepsRefl ws_cyAtASet) ws_cyEdgeAB ws_cyAtBSet) ws_cyEdgeBA
				ws_cyAtASet))
		(theorem F pub ws_cyRepeat ((K class))
			#"pNat K -> ws_steps ws_cyM (ms (ms (ms mz))) (pMul (ms (ms mz)) K) ws_cyAtA ws_cyAtA"
			'(ws_cyPump ws_cyEdgeAB ws_cyEdgeBA ws_cyAtASet ws_cyAtBSet))
		# For every natural `K`, exactly `1 + 2 * K` genuine edges lead from the booted module back to `ws_cyAtA` at budget 3
		(theorem F pub ws_cyBootLaps ((K class))
			#"pNat K -> ws_steps ws_cyM (ms (ms (ms mz))) (pAdd (ms mz) (pMul (ms (ms mz)) K)) (ws_boot ws_cyM bytes_empty) ws_cyAtA"
			'(ws_cyLapsFrom
				(mpbir (ws_cyStepsCongS ws_cyBoot)
					(ws_stepsNext (ws_stepsRefl ws_cyStartSet) (ws_cyEntry ws_cyLe23) ws_cyAtASet))
				ws_cyEdgeAB ws_cyEdgeBA ws_cyAtASet ws_cyAtBSet))
		# At budget 2 the entry admits at equality and the first `return_call` traps
		(theorem F pub ws_cyLow ()
			#"ws_steps ws_cyM (ms (ms mz)) (ms (ms mz)) (ws_boot ws_cyM bytes_empty) (ws_budget ws_cyMem)"
			'(mpbir (ws_cyStepsCongS ws_cyBoot)
				(ws_stepsNext (ws_stepsNext (ws_stepsRefl ws_cyStartSet) ws_cyEntryExact ws_cyAtASet)
					ws_cyEdgeLow ws_cyBudgetSet)))))
