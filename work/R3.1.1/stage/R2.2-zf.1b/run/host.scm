# Transpiled once from R3.1.1/stage/R2.2-zf.1b/run/host.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b run host)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b path path) F) R3.1.1/stage/R2.2-zf.1b/path/path:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/run/host"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/path/path:F)
		# `Z - N` on naturals: the `K` with `N + K = Z`
		(def F ws_minus ((Z N class) (dummy k x set)) class
			#"{x | E. k (finiteNat k /\ pAdd N k = Z /\ x es. k)}")
		# 4.4 zero-filled memory of `Z` octets holding the single active data segment at offset 0
		(def F ws_image ((D Z class)) class #"ws_app D (seq_rep mz (ws_minus Z (ws_len D)))")
		(def F ws_memSize ((M class)) class #"pMul (ws_pages M) ws_page")
		(def F ws_fits ((M class)) wff #"ws_le (ws_len (ws_data M)) (ws_memSize M)")
		# Invoke the exported function 0 with host arguments `Args` (operand stack order): no frames, no slots used
		(def F ws_invoke ((M Args class)) class
			#"ws_run (ws_cons (ws_inst ws_tCall mz) mz) Args bytes_empty mz mz mz (ws_image (ws_data M) (ws_memSize M))")
		# Instantiation traps before entry if the data does not fit
		(def F ws_boot ((M Args class)) class #"ws_if (ws_fits M) (ws_invoke M Args) (ws_bounds mz)")
		(theorem F pub ws_bootReject ((M Args class) (h #"~ ws_fits M")) #"ws_boot M Args = ws_bounds mz"
			'(ws_ifF h))
		(theorem F pub ws_bootAccept ((M Args class) (h #"ws_fits M")) #"ws_boot M Args = ws_invoke M Args"
			'(ws_ifT h))
		(theorem F pub ws_rejectActive ((Fs X T N Args class) (hx #"ws_isSet X") (ht #"seq_of T N seq_univ"))
			#"ws_boot (ws_module Fs mz (seq_cons X T)) Args = ws_bounds mz"
			'(ws_ifF @ mtbir
				(ws_leCong (mEqTr (ws_lenEq ws_getData) (ws_lenOf (ws_consSeq (ws_univ hx) ht)))
					(mEqTr (pMulEq ws_getPages mEqId) (Dmul01 (La1i tu10000) tru))) @ mtbir
				(ordSucc (seq_nat ht) pZeroNat) (ordZeroLeast (seq_nat ht))))
		(theorem F ws_minusAt ((Z N class) (x set) (bound k set))
			#"x ec. ws_minus Z N <-> E. k (finiteNat k /\ pAdd N k = Z /\ x es. k)"
			(fresh '(mBeta @ exeqd @ aneq2d elemEq)))
		(theorem F pub ws_minusOf ((Z N K class)) #"pNat N -> pNat K -> pAdd N K = Z -> ws_minus Z N = K"
			(fresh
				'(exp @ exp @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
					(syl5 (bi1i ws_minusAt) @ Lcom12 @ !! eex k @ Lcom12 @ exp @ mpbid
						(Lsyl bCEval @ Lmpd (sylc Teqtr4 (Lsyl anlr anr) (Lsyl anr anl)) @ Lmpd
							(Lsyl anll anl) @ sylc word_cancel (Lsyl bNatCv (Lsyl anll anr)) (Lsyl anlr anl))
						(Lsyl (bi2i mMember) anrr))
					(exp @ !! opsUseNat e (Lsyl anlr anl) @ Lsyl (bi2i ws_minusAt) @ Lsyl (!! iex e) @ iand
						(iand anrl (mEqTrd (Lsyl Taddeq2 anrr) (Lsyl anr (Lsyl anl anl))))
						(Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anrr) (Lsyl anr anl))))))
		(theorem F ws_repEqX ((X Y N class)) #"X = Y -> seq_rep X N = seq_rep Y N"
			(mm1-proof (tac-bind (ws-cc '(seq_rep X N) 'X) (lambda (%v1) (fresh %v1)))))
		(theorem F ws_minusEqN ((Z N M class)) #"N = M -> ws_minus Z N = ws_minus Z M"
			(mm1-proof (tac-bind (ws-cc '(ws_minus Z N) 'N) (lambda (%v2) (fresh %v2)))))
		(theorem F ws_isSetCong ((A B class)) #"A = B -> (ws_isSet A <-> ws_isSet B)"
			(fresh '(exeqd Teqeq2)))
		(theorem F ws_repSeqZ ((N class)) #"pNat N -> seq_of (seq_rep mz N) N seq_univ"
			(fresh
				'(!! opsUse z (La1i emptySet) @ mpbid
					(Lsyl seq_ofCong (Lsyl ws_repEqX (Lsyl mZeroBridge anr)))
					(Lmpd (La1i seq_univAt) (Lsyl seq_repSeq anl)))))))
