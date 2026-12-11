# Transpiled once from R2.2-zf.2a/run/bridge.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.2a run bridge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.2a run host) F) R2.2-zf.2a/run/host:)
		(only (R2.2-zf.1b core cong) ws-cc ws-cw))
	(export F)
	(begin
		(define F (unit "R2.2-zf.2a/run/bridge"))
		(import-unit F R2.2-zf.2a/run/host:F)
		# Memory invariant: exactly `pages * 65536` octets
		(def F ws_memOk ((Mem class)) wff #"bytes_seq (ws_mBytes Mem) (pMul (ws_mPages Mem) ws_page)")
		(theorem F ws_bseqCongN ((B N M class)) #"N = M -> (bytes_seq B N <-> bytes_seq B M)"
			(mm1-proof (tac-bind (ws-cw '(bytes_seq B N) 'N) (lambda (%v1) (fresh %v1)))))
		(theorem F ws_writeEqK ((S A W K L class)) #"K = L -> seq_write S A W K = seq_write S A W L"
			(mm1-proof (tac-bind (ws-cc '(seq_write S A W K) 'K) (lambda (%v2) (fresh %v2)))))
		# A one-octet little-endian encoding is the octet itself
		(theorem F ws_lev1One ((c x set)) #"iterEdge c x wasm_lev1 -> c = bytes_one x"
			(fresh
				(let*
					((step '(Lsyl anr anrl)) (lev0 '(Lsyl (bi1i wasm_lev0At) anrr)) (bB `(Lsyl anll ,step))
						(pq0 `(mEqTrd (sylc pMulEq (Lsyl anr ,lev0) (La1i mEqId)) (Dmul01 (La1i tu100)))))
					`(!! wasm_use3 b q t (bi1i (!! wasm_levSAt b q t))
						(mEqTrd (Lsyl anl anrl)
							(mEqTrd (Lsyl (ws_catEq mEqId mEqId) (Lsyl anl ,lev0))
								(mEqTrd (Lsyl bytes_catEmptyR (sylc bytes_oneSeq ,bB (La1i mEqId))) (Lsyl seq_oneCong (mEqTrd (opsSym (Dadd01 (Lsyl bNatCv (Lsyl anl ,bB)))) (mEqTrd (Lsyl Taddeq1 (opsSym ,pq0)) (Lsyl anr ,step)))))))))))
		(theorem F pub ws_inMemBridge ((Mem E class))
			#"ws_memOk Mem -> pNat E -> ws_in (ws_mPages Mem) E -> wasm_inMem (ws_mBytes Mem) (pMul (ws_mPages Mem) ws_page) E u1"
			'(exp @ exp @ iand (iand (iand anll anlr) (La1i tu1)) @ Lmpd anr @ !! eximd d @ exp @ iand
				(Lsyl anl anr)
				(mEqTrd (Lsyl Taddeq1 @ mEqTrd (La1i (Taddeq2 Tb10)) (Dadd12 (Lsyl anlr anl))) (Lsyl anr anr))))
		(theorem F ws_loadCong ((L N Mem A class) (x y set))
			#"x =s y -> (wasm_load L N Mem A x <-> wasm_load L N Mem A y)"
			(fresh '(exeqd @ aneq2d edgeR)))
		(theorem F ws_loadTo ((Mem E class) (x set))
			#"ws_memOk Mem -> pNat E -> wasm_load wasm_lev1 u1 (ws_mBytes Mem) E x -> x = ws_at (ws_mBytes Mem) E"
			(fresh
				(let*
					((g '(Lsyl anl anll)) (p '(Lsyl anr anll)) (zMz '(Lsyl mZeroBridge (Lsyl anr anl)))
						(eE '(Lsyl anr anr))
						(one `(mEqTrd (opsSym (Lsyl anl ,p)) (Lsyl ws_lev1One (Lsyl anr ,p))))
						(at
							`(mpbird (Lsyl seq_edgeCong ,one)
								(Lsyl (bi2i bytes_oneAt) (iand ,zMz (La1i mEqId)))))
						(ix `(mEqTrd (Lsyl Taddeq2 ,zMz) (mEqTrd (Dadd02 (Lsyl anlr ,g)) (opsSym ,eE)))))
					`(exp
						(exp
							(!! opsUse s anr
								(!! opsUse z (La1i emptySet) (!! opsUseNat e (Lsyl anlr (Lsyl anl anl)) (opsSym (Lmpd ,eE (Lmpd (Lsyl anr (mpbid (Lsyl bytes_sliceIndex ,ix) ,at)) (Lsyl ws_atVal (Lsyl (bi1i seq_bytes) (Lsyl anll ,g))))))))))))))
		(theorem F pub ws_loadBridge ((Mem E class) (x set))
			#"ws_memOk Mem -> pNat E -> ws_in (ws_mPages Mem) E -> (wasm_load wasm_lev1 u1 (ws_mBytes Mem) E x <-> x = ws_at (ws_mBytes Mem) E)"
			(fresh
				'(exp @ exp @ ibid (sylc ws_loadTo anll anlr) @ exp @ !! opsUse y
					(Lsyl (wasm_loadTotal wasm_lev1Ok) (Lsyl (Lmpd anr (sylc ws_inMemBridge anll anlr)) anl))
					@ mpbird
					(Lsyl ws_loadCong @ Lsyl (bi1i mSetEq) @ mEqTrd anlr @ opsSym @ Lmpd anr @ sylc ws_loadTo
						(Lsyl anll anll) (Lsyl anlr anll)) anr)))
		# As `ws_remOf` of `tests`, which `run/` does not import
		(theorem F ws_remMem ((T M class) (x set) (bound r set))
			#"x ec. ws_rem T M <-> E. r (finiteNat r /\ paRem T M r /\ x es. r)"
			(fresh '(mBeta @ exeqd @ aneq2d elemEq)))
		(theorem F ws_remIs ((T M R class)) #"pNat M -> pNat R -> paRem T M R -> ws_rem T M = R"
			(fresh
				'(exp @ exp @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
					(syl5 (bi1i ws_remMem) @ Lcom12 @ !! eex k @ Lcom12 @ exp @ mpbid
						(Lsyl bCEval @ Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anr) @ Lmpd (Lsyl anlr anl) @
							sylc word_remUnique (Lsyl anll anl) (Lsyl bNatCv (Lsyl anll anr)))
						(Lsyl (bi2i mMember) anrr))
					(exp @ !! opsUseNat e (Lsyl anlr anl) @ Lsyl (bi2i ws_remMem) @ Lsyl (!! iex e) @ iand
						(iand anrl (mpbird (Lsyl word_remCongR anrr) (Lsyl anr (Lsyl anl anl))))
						(Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anrr) (Lsyl anr anl))))))
		# `store8` writes the one-octet encoding of the low octet
		(theorem F pub ws_storeBridge ((Mem E X class) (x set))
			#"pNat X -> x = ws_rem X word_mod8 -> wasm_store wasm_lev1 u1 (ws_mBytes Mem) E x (ws_store1 (ws_mBytes Mem) E X)"
			(fresh
				(let*
					((remR '(Lmpd (Lsyl anr anr) (sylc ws_remIs (La1i tu100) (Lsyl bNatCv (Lsyl anl anr)))))
						(wbx
							`(mpbird (Lsyl word_belowCong (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anr anl) ,remR)))
								(iand (Lsyl anl anr) (Lsyl anl (Lsyl anr anr))))))
					`(exp
						(!! opsUse r (Lsyl (word_remTotal tu100 wasm_zeroLt8) anl)
							(Lmpd (Lsyl (wasm_levE wasm_lev1Ok) ,wbx)
								(!! eximd c (exp (iand anr (mEqTrd (La1i (ws_writeEqK (Teqcom Tb10))) (Lsyl wasm_writeCongW (mEqTrd (Lsyl seq_oneCong (opsSym (Lsyl anr anll))) (opsSym (Lsyl ws_lev1One anr))))))))))))))
		(theorem F ws_memOkOf ((P Oct class)) #"ws_memOk (ws_memory P Oct) <-> bytes_seq Oct (pMul P ws_page)"
			'(bitr (wasm_bseqCong ws_getMBytes) (ws_bseqCongN (pMulEq ws_getMPages mEqId))))
		(theorem F ws_repOct ((N class)) #"pNat N -> seq_of (seq_rep mz N) N seq_octets"
			(fresh
				'(!! opsUseZero z @ mpbid (Lsyl seq_ofCong (Lsyl ws_repEqX (Lsyl mZeroBridge anr))) @ sylc
					seq_repSeq anl @ Lsyl (bi2i seq_octetsAt)
					(iand (Lsyl finiteZero anr)
						(mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (La1i wasm_zeroLt8))))))
		(theorem F pub ws_memOkStore ((Mem E X class))
			#"ws_memOk Mem -> pNat E -> ws_in (ws_mPages Mem) E -> pNat X -> ws_memOk (ws_memory (ws_mPages Mem) (ws_store1 (ws_mBytes Mem) E X))"
			(fresh
				'(exp @ exp @ exp @ Lsyl (bi2i ws_memOkOf) @ !! opsUse r
					(Lsyl (word_remTotal tu100 wasm_zeroLt8) anr) @ sylc (wasm_storeSeq wasm_lev1Ok)
					(Lsyl (Lmpd anlr (sylc ws_inMemBridge an3l (Lsyl anr anll))) anl) @ sylc ws_storeBridge
					(Lsyl anr anl) @ opsSym @ Lmpd (Lsyl anr anr) @ sylc ws_remIs (La1i tu100)
					(Lsyl bNatCv (Lsyl anl anr)))))
		(theorem F pub ws_memOkGrow ((Mem D class))
			#"ws_memOk Mem -> pNat (ws_mPages Mem) -> pNat D -> ws_memOk (ws_grown Mem D)"
			'(exp @ exp @ Lsyl (bi2i ws_memOkOf) @ mpbird
				(Lsyl ws_bseqCongN (Daddmul anlr anr (La1i tu10000))) @ Lsyl (bi2i seq_bytes) @ sylc ws_appSeq
				(Lsyl (bi1i seq_bytes) anll) (Lsyl ws_repOct (sylc pMulNat anr (La1i tu10000)))))
		(theorem F pub ws_memOkBoot ((M N class))
			#"bytes_seq (ws_data M) N -> pNat (ws_pages M) -> ws_fits M -> ws_memOk (ws_memory (ws_pages M) (ws_image (ws_data M) (ws_memSize M)))"
			(fresh
				(let*
					((dS '(Lsyl (bi1i seq_bytes) (Lsyl anll anl))) (lenD `(Lsyl ws_lenOf ,dS))
						(nN `(Lsyl seq_nat ,dS)) (nd '(Lsyl bNatCv (Lsyl anl anr)))
						(e3
							`(mpbid
								(sylc pPeano2 (sylc pAddNat ,nN ,nd) (sylc pMulNat (Lsyl anlr anl) (La1i tu10000)))
								(mEqTrd (opsSym (DaddS1 ,nN ,nd)) (mEqTrd (Lsyl Taddeq1 (Lsyl Tsuceq (opsSym ,lenD))) (Lsyl anr anr))))))
					`(exp
						(exp
							(Lsyl (bi2i ws_memOkOf)
								(!! opsUse d anr (mpbird (Lsyl ws_bseqCongN (opsSym ,e3)) (mpbird (Lsyl wasm_bseqCong (Lsyl (ws_appEq mEqId) (Lsyl ws_repEq (mEqTrd (Lsyl ws_minusEqN ,lenD) (Lmpd ,e3 (sylc ws_minusOf ,nN ,nd)))))) (Lsyl (bi2i seq_bytes) (sylc ws_appSeq ,dS (Lsyl ws_repOct ,nd))))))))))))
		(theorem F ws_runPushEq ((R Y Z K V L F U Mem class))
			#"Y = Z -> ws_run R (seq_cons Y K) V L F U Mem = ws_run R (seq_cons Z K) V L F U Mem"
			(mm1-proof (tac-bind (ws-cc '(ws_run R (seq_cons Y K) V L F U Mem) 'Y) (lambda (%v3) (fresh %v3)))))
		# An in-bounds `load8_u` pushes the `wasm_load` value
		(theorem F pub ws_ruleLoadVal
			((O I R B K V L F U Mem N class) (x set) (hb #"ws_isSet B") (hk #"seq_of K N seq_univ")
				(h #"ws_in (ws_mPages Mem) (ws_ea B I)"))
			#"ws_memOk Mem -> pNat (ws_ea B I) -> wasm_load wasm_lev1 u1 (ws_mBytes Mem) (ws_ea B I) x -> ws_cLoad (ws_run (ws_cons (ws_inst O I) R) (seq_cons B K) V L F U Mem) = ws_run R (seq_cons x K) V L F U Mem"
			'(exp @ exp @ mEqTrd (La1i (ws_ruleLoadHit hb hk h)) @ Lsyl ws_runPushEq @ opsSym @ Lmpd anr @
				sylc ws_loadTo anll anlr))))
