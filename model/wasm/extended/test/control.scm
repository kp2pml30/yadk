# Transpiled once from R2.2-zf.2a/tests/control.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended test control)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm extended run host) F) model/wasm/extended/run/host:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/test/control"))
		(import-unit F model/wasm/extended/run/host:F)
		# R2.2-slice `control/check/witness`: crossing a label, landing on a block label, loop re-entry, implicit refund
		(def F ws_ctInner () class #"ws_label mz mz mz (seq_cons (ms mz) bytes_empty) mz")
		(def F ws_ctOuter () class #"ws_label mz (ms mz) mz (seq_cons mz bytes_empty) mz")
		(def F ws_ctNested () class
			#"ws_run (ws_cons (ws_inst ws_tBr (ms mz)) mz) bytes_empty mz (ws_cons ws_ctInner (ws_cons ws_ctOuter mz)) mz mz mz")
		(def F ws_ctExposed () class
			#"ws_run (ws_cons (ws_inst ws_tBr mz) mz) (seq_cons (ms mz) bytes_empty) mz (ws_cons ws_ctOuter mz) mz mz mz")
		(def F ws_ctPopped () class #"ws_run mz (seq_cons (ms mz) (seq_cons mz bytes_empty)) mz mz mz mz mz")
		(def F ws_ctLooper () class #"ws_cons (ws_inst ws_tBr mz) mz")
		(def F ws_ctLooping () class
			#"ws_run ws_ctLooper bytes_empty mz (ws_cons (ws_label (ms mz) mz ws_ctLooper (seq_cons mz bytes_empty) mz) mz) mz mz mz")
		(theorem F ws_ctSeq1 () #"seq_of (seq_cons (ms mz) bytes_empty) (ms mz) seq_univ"
			'(ws_consSeq (ws_univ (ws_natSet (pSuccNat pZeroNat))) (! seq_emptySeq seq_univ)))
		(theorem F ws_oneSeqC ((X class)) #"ws_isSet X -> seq_of (bytes_one X) (ms mz) seq_univ"
			'(!! opsUse x Lid @ mpbid (Lsyl seq_ofCong (Lsyl seq_oneCong anr))
				(La1i (seq_oneSeq (! seq_univAt x)))))
		(theorem F ws_appOne ((X T class) (h #"ws_isSet X"))
			#"ws_app (seq_cons X bytes_empty) T = seq_cons X T"
			'(mEqTr
				(ws_appEq
					(mEqTr (Teqcom (ws_catEq mEqId (ws_lenOf (ws_oneSeqC h)) mEqId))
						(ws_appEmptyR (ws_oneSeqC h))) mEqId) (ws_catEq mEqId (ws_lenOf (ws_oneSeqC h)) mEqId)))
		(theorem F pub ws_ctCrossInner ((M B class)) #"ws_next M B ws_ctNested = ws_ctExposed"
			'(mEqTr (ws_doBr ws_runLive ws_getCode) @ mEqTr (ws_ruleBrBubble pZeroNat) @ ws_runEq mEqId
				(mEqTr (ws_appEq mEqId (ws_lOuterOf mEqId)) (ws_appEmptyL ws_ctSeq1)) mEqId mEqId mEqId mEqId
				mEqId))
		(theorem F pub ws_ctLandOuter ((M B class)) #"ws_next M B ws_ctExposed = ws_ctPopped"
			'(mEqTr (ws_doBr ws_runLive ws_getCode) @ mEqTr
				(ws_ruleBrBlock
					(mpbir (ws_leCong mEqId (ws_lenOf ws_ctSeq1)) (ordLtSuccSelf (pSuccNat pZeroNat)))) @
				ws_runEq mEqId
				(mEqTr (ws_appEq (ws_takeAll ws_ctSeq1) mEqId) (ws_appOne (ws_natSet (pSuccNat pZeroNat))))
				mEqId mEqId mEqId mEqId mEqId))
		(theorem F pub ws_ctNestedResult ((M B class)) #"ws_next M B (ws_next M B ws_ctNested) = ws_ctPopped"
			'(mEqTr (ws_nextCong ws_ctCrossInner) ws_ctLandOuter))
		(theorem F pub ws_ctLoopStart ((M B class))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tLoop (ws_pr (ws_pr bytes_empty bytes_empty) ws_ctLooper)) mz) (seq_cons mz bytes_empty) mz mz mz mz mz) = ws_ctLooping"
			'(mEqTr (ws_doLoop ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoop0 (ws_consSeq (ws_univ (ws_natSet pZeroNat)) (! seq_emptySeq seq_univ))) @
				ws_runEq mEqId mEqId mEqId (ws_prEq (ws_labelEq mEqId ws_lenEmpty mEqId mEqId mEqId) mEqId)
				mEqId mEqId mEqId))
		(theorem F pub ws_ctLoopRestart ((M B class)) #"ws_next M B ws_ctLooping = ws_ctLooping"
			'(mEqTr (ws_doBr ws_runLive ws_getCode) (ws_ruleBrLoop0 (! seq_emptySeq seq_univ))))
		(theorem F pub ws_ctImplicitRefund ((M B R Ou Vs Ls Fs U U2 Mem class))
			#"ws_next M B (ws_run mz (seq_cons (ms mz) bytes_empty) bytes_empty mz (ws_cons (ws_frame (ms mz) R Ou Vs Ls U2) Fs) U Mem) = ws_run R (ws_app (seq_cons (ms mz) bytes_empty) Ou) Vs Ls Fs U2 Mem"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) @ mEqTr (ws_ruleEndFrame (ws_lenOf ws_ctSeq1)) @ mEqTr
				(ws_ruleReturnFrame
					(mpbir (ws_leCong mEqId (ws_lenOf ws_ctSeq1)) (ordLtSuccSelf (pSuccNat pZeroNat))))
				(ws_runEq mEqId (ws_appEq (ws_takeAll ws_ctSeq1) mEqId) mEqId mEqId mEqId mEqId mEqId)))
		(theorem F pub ws_ctImplicitLabel ((M B R Ou Vs Ls Fs U U2 Mem class))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tBr mz) mz) (seq_cons (ms mz) bytes_empty) bytes_empty mz (ws_cons (ws_frame (ms mz) R Ou Vs Ls U2) Fs) U Mem) = ws_run R (ws_app (seq_cons (ms mz) bytes_empty) Ou) Vs Ls Fs U2 Mem"
			'(mEqTr (ws_doBr ws_runLive ws_getCode) @ mEqTr ws_ruleBrImplicit @ mEqTr
				(ws_ruleReturnFrame
					(mpbir (ws_leCong mEqId (ws_lenOf ws_ctSeq1)) (ordLtSuccSelf (pSuccNat pZeroNat))))
				(ws_runEq mEqId (ws_appEq (ws_takeAll ws_ctSeq1) mEqId) mEqId mEqId mEqId mEqId mEqId)))
		(theorem F pub ws_ctBadDepth ((M B R K V F U Mem class))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tBr (ms mz)) R) K V mz F U Mem) = ws_bad Mem"
			'(mEqTr (ws_doBr ws_runLive ws_getCode) (ws_ruleBrTooDeep pZeroNat)))))
