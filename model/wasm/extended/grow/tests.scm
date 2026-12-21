# Transpiled once from R2.2-zf.2a/grow/tests.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended grow tests)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm extended test tests) F) model/wasm/extended/test/tests:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/grow/tests"))
		(import-unit F model/wasm/extended/test/tests:F)
		# One page grown by one: two pages, the old octets followed by a zero page
		(def F ws_grTwo ((Oct class)) class #"ws_memory (ms (ms mz)) (ws_app Oct (seq_rep mz ws_page))")
		(theorem F ws_grN1 () #"pNat (ms mz)"
			'(pSuccNat pZeroNat))
		(theorem F ws_grN2 () #"pNat (ms (ms mz))"
			'(pSuccNat ws_grN1))
		(theorem F ws_grOnePlusOne () #"pAdd (ms mz) (ms mz) = ms (ms mz)"
			'(mEqTr (pAddS ws_grN1 pZeroNat) (Tsuceq (pAdd0 ws_grN1))))
		(theorem F ws_grTwoPlusOne () #"pAdd (ms (ms mz)) (ms mz) = ms (ms (ms mz))"
			'(mEqTr (pAddS ws_grN2 pZeroNat) (Tsuceq (pAdd0 ws_grN2))))
		(theorem F ws_grEaPage () #"ws_ea u10000 ws_dtArg = u10000"
			'(mEqTr (pAddEq mEqId ws_sndPr) (pAdd0 tu10000)))
		(theorem F ws_grPageLtTwo () #"paLT u10000 (pMul (ms (ms mz)) ws_page)"
			'(mpbi (bitr (word_ltCongL (pAdd0 tu10000)) (ordLtCongR (Teqcom (Tmul21 tu10000))))
				(bytes_shiftLt (La1i tu10000) (La1i pZeroNat) (La1i ws_zeroLtPage) tru)))
		# `ws_grown` adds `D` to the page count and appends `D` zero pages to the octets
		(theorem F pub ws_grownPages ((Mem D class)) #"ws_mPages (ws_grown Mem D) = pAdd (ws_mPages Mem) D"
			'ws_getMPages)
		(theorem F pub ws_grownSeq ((Mem N D class) (h #"seq_of (ws_mBytes Mem) N seq_univ") (hd #"pNat D"))
			#"seq_of (ws_mBytes (ws_grown Mem D)) (pAdd N (pMul D ws_page)) seq_univ"
			'(mpbir (seq_ofCong ws_getMBytes) (ws_appSeq h (ws_repSeqZ (pMulNat hd tu10000)))))
		(theorem F ws_grownCat ((Mem N D class) (h #"seq_of (ws_mBytes Mem) N seq_univ"))
			#"ws_mBytes (ws_grown Mem D) = bytes_cat (ws_mBytes Mem) N (seq_rep mz (pMul D ws_page))"
			'(mEqTr ws_getMBytes (ws_catEq mEqId (ws_lenOf h) mEqId)))
		# Below the old length the octet is the old one; at `N + J` with `J < D * 65536` it is zero
		(theorem F pub ws_grownOld
			((Mem N D I class) (h #"seq_of (ws_mBytes Mem) N seq_univ") (hd #"pNat D") (hi #"pNat I")
				(lt #"paLT I N"))
			#"ws_at (ws_mBytes (ws_grown Mem D)) I = ws_at (ws_mBytes Mem) I"
			'(mEqTr (ws_atEq (ws_grownCat h) mEqId) (ws_atCatL h (ws_repSeqZ (pMulNat hd tu10000)) hi lt)))
		(theorem F pub ws_grownNew
			((Mem N D J I class) (h #"seq_of (ws_mBytes Mem) N seq_univ") (hd #"pNat D") (hj #"pNat J")
				(e #"pAdd N J = I") (lt #"paLT J (pMul D ws_page)"))
			#"ws_at (ws_mBytes (ws_grown Mem D)) I = mz"
			'(mEqTr (ws_atEq (ws_grownCat h) mEqId) @ mEqTr
				(ws_atCatR h (ws_repSeqZ (pMulNat hd tu10000)) hj e) (ws_repAt0 (pMulNat hd tu10000) hj lt)))
		(theorem F pub ws_grOne ((Oct class)) #"ws_grown (ws_memory (ms mz) Oct) (ms mz) = ws_grTwo Oct"
			'(ws_memoryEq (mEqTr (pAddEq ws_getMPages mEqId) ws_grOnePlusOne)
				(ws_appEq ws_getMBytes (ws_repEq (Tmul11 tu10000)))))
		# WF1.4 witnesses in any module of maximum 2 pages (slice-2 `grow/tests`), for any octets
		(theorem F pub ws_grAtLimit ((M B Oct class) (hm #"ws_maxPages M = ms (ms mz)"))
			#"ws_next M B (ws_dtRun ws_tGrow mz (seq_cons (ms mz) bytes_empty) (ws_memory (ms mz) Oct)) = ws_dtEnd (seq_cons (ms mz) bytes_empty) (ws_grTwo Oct)"
			'(mEqTr (ws_doGrow ws_runLive ws_getCode) @ mEqTr
				(ws_ruleGrowOk (ws_natSet ws_grN1) (! seq_emptySeq seq_univ)
					(mpbir (ws_leCong (mEqTr (pAddEq ws_getMPages mEqId) ws_grOnePlusOne) hm)
						(ordLtSuccSelf ws_grN2))) @ ws_runEq mEqId (seq_consCongX ws_getMPages) mEqId mEqId
				mEqId mEqId ws_grOne))
		(theorem F pub ws_grOverLimit ((M B Oct class) (hm #"ws_maxPages M = ms (ms mz)"))
			#"ws_next M B (ws_dtRun ws_tGrow mz (seq_cons (ms mz) bytes_empty) (ws_memory (ms (ms mz)) Oct)) = ws_dtEnd (seq_cons ws_m32 bytes_empty) (ws_memory (ms (ms mz)) Oct)"
			'(mEqTr (ws_doGrow ws_runLive ws_getCode)
				(ws_ruleGrowFail (ws_natSet ws_grN1) (! seq_emptySeq seq_univ)
					(mtbir (ws_leCong (mEqTr (pAddEq ws_getMPages mEqId) ws_grTwoPlusOne) hm)
						(ordIrrefl (pSuccNat ws_grN2))))))
		# Growing by 0 at the maximum succeeds and pushes the current count
		(theorem F pub ws_grZeroAtMax
			((M B P Oct N class) (hm #"ws_maxPages M = P") (hp #"pNat P") (ho #"seq_of Oct N seq_univ"))
			#"ws_next M B (ws_dtRun ws_tGrow mz (seq_cons mz bytes_empty) (ws_memory P Oct)) = ws_dtEnd (seq_cons P bytes_empty) (ws_memory P Oct)"
			'(mEqTr (ws_doGrow ws_runLive ws_getCode) @ mEqTr
				(ws_ruleGrowOk (ws_natSet pZeroNat) (! seq_emptySeq seq_univ)
					(mpbir (ws_leCong (mEqTr (pAddEq ws_getMPages mEqId) (pAdd0 hp)) hm) (ordLtSuccSelf hp)))
				@ ws_runEq mEqId (seq_consCongX ws_getMPages) mEqId mEqId mEqId mEqId
				(ws_memoryEq (mEqTr (pAddEq ws_getMPages mEqId) (pAdd0 hp))
					(mEqTr (ws_appEq ws_getMBytes (mEqTr (ws_repEq (Tmul01 tu10000)) ws_repZero))
						(ws_appEmptyR ho)))))
		(theorem F pub ws_grSizeTwo ((M B Oct class))
			#"ws_next M B (ws_dtRun ws_tSize mz bytes_empty (ws_grTwo Oct)) = ws_dtEnd (seq_cons (ms (ms mz)) bytes_empty) (ws_grTwo Oct)"
			'(mEqTr (ws_doSize ws_runLive ws_getCode) @ mEqTr ws_ruleSize
				(ws_runEq mEqId (seq_consCongX ws_getMPages) mEqId mEqId mEqId mEqId mEqId)))
		# Address 65536 reads 0 in the grown memory and traps in the one-page memory
		(theorem F ws_grInTwo ((Oct class)) #"ws_in (ws_mPages (ws_grTwo Oct)) (ws_ea u10000 ws_dtArg)"
			'(mpbir (ws_inEq ws_getMPages ws_grEaPage) ws_grPageLtTwo))
		(theorem F pub ws_grReadNew ((M B Oct class) (ho #"seq_of Oct u10000 seq_univ"))
			#"ws_next M B (ws_dtRun ws_tLoad ws_dtArg (seq_cons u10000 bytes_empty) (ws_grTwo Oct)) = ws_dtEnd (seq_cons mz bytes_empty) (ws_grTwo Oct)"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoadHit (ws_natSet tu10000) (! seq_emptySeq seq_univ) ws_grInTwo) @ ws_runEq mEqId
				(seq_consCongX @ mEqTr (ws_atEq (Teqcom (ws_sndEq ws_grOne)) ws_grEaPage) @ ws_grownNew
					(mpbir (seq_ofCong ws_getMBytes) ho) ws_grN1 pZeroNat (pAdd0 tu10000)
					(mpbir (ordLtCongR (Tmul11 tu10000)) ws_zeroLtPage)) mEqId mEqId mEqId mEqId mEqId))
		(theorem F pub ws_grOldOOB ((M B Oct class))
			#"ws_next M B (ws_dtRun ws_tLoad ws_dtArg (seq_cons u10000 bytes_empty) (ws_memory (ms mz) Oct)) = ws_bounds (ws_memory (ms mz) Oct)"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode)
				(ws_ruleLoadMiss (ws_natSet tu10000) (! seq_emptySeq seq_univ)
					(mtbir (bitr (ws_inCong ws_grEaPage) (ordLtCongR ws_dtPg)) (ordIrrefl tu10000)))))))
