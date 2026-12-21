# Transpiled once from R2.2-zf.2a/multi/unit.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended multi unit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended test control) F) model/wasm/extended/test/control:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/multi/unit"))
		(import-unit F model/wasm/extended/test/control:F)
		# Value type lists in declaration order: `(i32 i64)` and `(i64)`
		(def F ws_mPair () class #"seq_cons mz (seq_cons (ms mz) bytes_empty)")
		(def F ws_mI64 () class #"seq_cons (ms mz) bytes_empty")
		(theorem F ws_mSeq2
			((X Y K N class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hk #"seq_of K N seq_univ"))
			#"seq_of (seq_cons X (seq_cons Y K)) (ms (ms N)) seq_univ"
			'(ws_consSeq (ws_univ hx) (ws_consSeq (ws_univ hy) hk)))
		(theorem F ws_mPair2 ((X Y class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"seq_of (seq_cons X (seq_cons Y bytes_empty)) (ms (ms mz)) seq_univ"
			'(ws_mSeq2 hx hy (! seq_emptySeq seq_univ)))
		(theorem F ws_mLen2
			((X Y K N class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hk #"seq_of K N seq_univ"))
			#"ws_le (ms (ms mz)) (ws_len (seq_cons X (seq_cons Y K)))"
			'(mpbir (ws_leCong mEqId (ws_lenOf (ws_mSeq2 hx hy hk)))
				(mpbir (ordSucc (pSuccNat pZeroNat) (pSuccNat (pSuccNat (seq_nat hk)))) @ mpbir
					(ordSucc pZeroNat (pSuccNat (seq_nat hk))) @ ordNonzero (pSuccNat (seq_nat hk))
					(pPeano1 (seq_nat hk)))))
		# Indices below 2 are 0 or 1
		(theorem F ws_below2
			((G Q wff) (i set) (h #"G -> word_below (ms (ms mz)) i") (z #"G -> i = mz -> Q")
				(o #"G -> i = ms mz -> Q"))
			#"G -> Q"
			'(Lmpd (sylc ordSuccBound (Lsyl indNatCv (Lsyl anl h)) (Lsyl anr h)) @ eord
				(exp @ Lmpd
					(mpbid (anwl (sylc pPeano2 (Lsyl indNatCv (Lsyl anl h)) (La1i (pSuccNat pZeroNat)))) anr)
					(anwl o))
				(exp @ Lmpd
					(sylc ordLtOne (anwl (Lsyl indNatCv (Lsyl anl h)))
						(ordSuccDown (anwl (Lsyl indNatCv (Lsyl anl h))) (La1i (pSuccNat pZeroNat)) anr))
					(anwl z))))
		(theorem F ws_dropTwoI ((X Y K N class) (hy #"ws_isSet Y"))
			#"seq_of K N seq_univ -> seq_drop (seq_cons X (seq_cons Y K)) (ms (ms mz)) = K"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				'(opsSym @ ws_extR Lid (La1i bytes_cleanRel) @ !! iald i @ !! iald b @ seq_guardIff
					(exp @ Lsyl anl @ Lsyl anl @ sylc seq_bound anl anr) (La1i @ Lsyl anl (bi1i seq_dropAt))
					(exp @ !! opsUse m (La1i successorExists) @ !! opsUse n (La1i successorExists) @ bicomd @
						bitrd
						(sylc seq_dropIndex (Lsyl anlr anl)
							(mEqTrd (DaddS1 (La1i (pSuccNat pZeroNat)) (Lsyl indNatCv (Lsyl anlr anl))) @
								mEqTrd (Tsuceqd (Dadd11 (Lsyl indNatCv (Lsyl anlr anl)))) @ mEqTrd
								(Tsuceqd (opsSym (Lsyl mSuccBridge anlr))) (opsSym (Lsyl mSuccBridge anr)))) @
						bitrd
						(Lmpd (Lsyl mSuccBridge anr) @ sylc ws_consTail (Lsyl (ws_consSeq (ws_univ hy)) an3l)
							(sylc finiteStep (Lsyl anlr anl) anlr))
						(Lmpd (Lsyl mSuccBridge anlr) @ sylc ws_consTail an3l (Lsyl anlr anl))))))
		(theorem F pub ws_dropTwo ((X Y K N class) (hy #"ws_isSet Y") (hk #"seq_of K N seq_univ"))
			#"seq_drop (seq_cons X (seq_cons Y K)) (ms (ms mz)) = K"
			'(ws_dropTwoI hy hk))
		(theorem F ws_takeTwoI ((X Y K N class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"seq_of K N seq_univ -> seq_take (seq_cons X (seq_cons Y K)) (ms (ms mz)) = seq_cons X (seq_cons Y bytes_empty)"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(opsSym @ ws_extR (La1i (ws_mPair2 hx hy)) (La1i bytes_cleanRel) @ !! iald i @ !! iald b @
					seq_guardIff (exp @ Lsyl anl @ sylc seq_bound (La1i (ws_mPair2 hx hy)) anr)
					(La1i @ Lsyl anl (bi1i seq_takeAt))
					(exp @ bitr4d
						(ws_below2 anr
							(exp @ bitr4d
								(sylc seq_consHead (La1i (ws_consSeq (ws_univ hy) (! seq_emptySeq seq_univ))) anr)
								(sylc seq_consHead (Lsyl (ws_consSeq (ws_univ hy)) anll) anr))
							(exp @ !! opsUse e (La1i emptySet) @ bitr4d
								(bitrd (Lmpd (mEqTrd anlr (Tsuceqd (opsSym (Lsyl mZeroBridge anr)))) (sylc ws_consTail (La1i (ws_consSeq (ws_univ hy) (! seq_emptySeq seq_univ))) (Lsyl lit_fin (mpbird (Lsyl bNatCong (Lsyl mZeroBridge anr)) (La1i pZeroNat))))) (sylc seq_consHead (La1i (! seq_emptySeq seq_univ)) (Lsyl mZeroBridge anr)))
								(bitrd (Lmpd (mEqTrd anlr (Tsuceqd (opsSym (Lsyl mZeroBridge anr)))) (sylc ws_consTail (Lsyl (ws_consSeq (ws_univ hy)) an3l) (Lsyl lit_fin (mpbird (Lsyl bNatCong (Lsyl mZeroBridge anr)) (La1i pZeroNat))))) (sylc seq_consHead an3l (Lsyl mZeroBridge anr)))))
						(bitrd (La1i seq_takeAt) (Lsyl bian1 anr))))))
		(theorem F pub ws_takeTwo
			((X Y K N class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hk #"seq_of K N seq_univ"))
			#"seq_take (seq_cons X (seq_cons Y K)) (ms (ms mz)) = seq_cons X (seq_cons Y bytes_empty)"
			'(ws_takeTwoI hx hy hk))
		# `[X, Y] ++ K` is `X : Y : K`
		(theorem F pub ws_appTwo
			((X Y K N class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hk #"seq_of K N seq_univ"))
			#"ws_app (seq_cons X (seq_cons Y bytes_empty)) K = seq_cons X (seq_cons Y K)"
			'(mEqTr
				(ws_catEq (Teqcom (ws_takeTwo hx hy hk)) (ws_lenOf (ws_mPair2 hx hy))
					(Teqcom (ws_dropTwo hy hk)))
				(seq_takeDrop (ws_mSeq2 hx hy hk) (pSuccNat (pSuccNat pZeroNat)) (seq_nat hk)
					(mEqTr (TaddS1 (pSuccNat pZeroNat) (seq_nat hk)) (Tsuceq (Tadd11 (seq_nat hk)))))))
		(theorem F ws_revTwoAt ((G wff) (X Y class) (i b set) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"G -> (bytes_at (seq_rev (seq_cons X (seq_cons Y bytes_empty)) (ms (ms mz))) i b <-> bytes_at (seq_cons Y (seq_cons X bytes_empty)) i b)"
			'(seq_guardIff (La1i @ Lsyl anl (bi1i (!! seq_revAt aux1)))
				(exp @ Lsyl anl @ sylc seq_bound (La1i (ws_mPair2 hy hx)) anr) @ exp @ ws_below2 anr
				(exp @ !! opsUse e (La1i emptySet) @ !! opsUse o (La1i successorExists) @ bitr4d
					(bitrd
						(Lmpd
							(mEqTrd (Taddeqd (Tsuceqd anllr) (mEqTrd (Lsyl mSuccBridge anr) (Tsuceqd (Lsyl mZeroBridge anlr)))) (Dadd11 (La1i (pSuccNat pZeroNat))))
							(sylc seq_revIndex (Lsyl anl (Lsyl anr an3l)) (sylc finiteStep (Lsyl lit_fin (mpbird (Lsyl bNatCong (Lsyl mZeroBridge anlr)) (La1i pZeroNat))) anr)))
						@ bitrd
						(Lmpd (Lsyl mSuccBridge anr)
							(sylc ws_consTail (La1i (ws_consSeq (ws_univ hy) (! seq_emptySeq seq_univ))) (Lsyl lit_fin (mpbird (Lsyl bNatCong (Lsyl mZeroBridge anlr)) (La1i pZeroNat)))))
						(sylc seq_consHead (La1i (! seq_emptySeq seq_univ)) (Lsyl mZeroBridge anlr)))
					(sylc seq_consHead (La1i (ws_consSeq (ws_univ hx) (! seq_emptySeq seq_univ))) anllr))
				(exp @ !! opsUse e (La1i emptySet) @ bitr4d
					(bitrd
						(Lmpd
							(mEqTrd (Taddeqd (Tsuceqd anlr) (Lsyl mZeroBridge anr)) (Dadd02 (La1i (pSuccNat (pSuccNat pZeroNat)))))
							(sylc seq_revIndex (Lsyl anl (Lsyl anr anll)) (Lsyl lit_fin (mpbird (Lsyl bNatCong (Lsyl mZeroBridge anr)) (La1i pZeroNat)))))
						(sylc seq_consHead (La1i (ws_consSeq (ws_univ hy) (! seq_emptySeq seq_univ)))
							(Lsyl mZeroBridge anr)))
					(bitrd
						(Lmpd (mEqTrd anlr (Tsuceqd (opsSym (Lsyl mZeroBridge anr))))
							(sylc ws_consTail (La1i (ws_consSeq (ws_univ hx) (! seq_emptySeq seq_univ))) (Lsyl lit_fin (mpbird (Lsyl bNatCong (Lsyl mZeroBridge anr)) (La1i pZeroNat)))))
						(sylc seq_consHead (La1i (! seq_emptySeq seq_univ)) (Lsyl mZeroBridge anr))))))
		# Reversal of a two-element list
		(theorem F pub ws_revTwo ((X Y class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"ws_rev (seq_cons X (seq_cons Y bytes_empty)) = seq_cons Y (seq_cons X bytes_empty)"
			'(mEqTr (ws_revEqN mEqId (ws_lenOf (ws_mPair2 hx hy)))
				(seq_ext (seq_revSeq (ws_mPair2 hx hy)) (ws_mPair2 hy hx)
					(!! ax_gen i @ !! ax_gen b @ ax_mp hx (ws_revTwoAt hx hy)))))
		(theorem F ws_mPairLen () #"ws_len ws_mPair = ms (ms mz)"
			'(ws_lenOf (ws_mPair2 (ws_natSet pZeroNat) (ws_natSet (pSuccNat pZeroNat)))))
		(theorem F ws_mI64Len () #"ws_len ws_mI64 = ms mz"
			'(ws_lenOf (ws_consSeq (ws_univ (ws_natSet (pSuccNat pZeroNat))) (! seq_emptySeq seq_univ))))
		# R2.2-slice2 `ctLoopTwo`: `loop (param i32 i64) (result i64)` on `X : Y : K` runs on `[X, Y]`, `K` waits (kind `ms 2`)
		(theorem F pub ws_muLoopTwo
			((M B Body R X Y K N V L F U Mem class) (hx #"ws_isSet X") (hy #"ws_isSet Y")
				(hk #"seq_of K N seq_univ"))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tLoop (ws_pr (ws_pr ws_mPair ws_mI64) Body)) R) (seq_cons X (seq_cons Y K)) V L F U Mem) = ws_run Body (seq_cons X (seq_cons Y bytes_empty)) V (ws_cons (ws_label (ms (ms (ms mz))) (ms mz) Body K R) L) F U Mem"
			'(mEqTr (ws_doLoop ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoop (mpbir (ws_leCong ws_mPairLen mEqId) (ws_mLen2 hx hy hk))) @ ws_runEq mEqId
				(mEqTr (ws_takeEq mEqId ws_mPairLen) (ws_takeTwo hx hy hk)) mEqId
				(ws_prEq
					(ws_labelEq (Tsuceq ws_mPairLen) ws_mI64Len mEqId
						(mEqTr (ws_dropEq mEqId ws_mPairLen) (ws_dropTwo hy hk)) mEqId) mEqId) mEqId mEqId
				mEqId))
		# `ctLoopBack`: `br 0` to that label re-enters the body with exactly the top two operands
		(theorem F pub ws_muLoopBack
			((M B R X Y K N V Body Ou Af L F U Mem class) (hx #"ws_isSet X") (hy #"ws_isSet Y")
				(hk #"seq_of K N seq_univ"))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tBr mz) R) (seq_cons X (seq_cons Y K)) V (ws_cons (ws_label (ms (ms (ms mz))) (ms mz) Body Ou Af) L) F U Mem) = ws_run Body (seq_cons X (seq_cons Y bytes_empty)) V (ws_cons (ws_label (ms (ms (ms mz))) (ms mz) Body Ou Af) L) F U Mem"
			'(mEqTr (ws_doBr ws_runLive ws_getCode) @ mEqTr
				(ws_ruleBrLoop (pSuccNat (pSuccNat pZeroNat)) (ws_mLen2 hx hy hk)) @ ws_runEq mEqId
				(ws_takeTwo hx hy hk) mEqId mEqId mEqId mEqId mEqId))
		# `ctLoopLeave`: the fallthrough `end` of that loop takes its one result above the waiting operands
		(theorem F pub ws_muLoopLeave ((M B X V Body Ou Af L F U Mem class) (hx #"ws_isSet X"))
			#"ws_next M B (ws_run mz (seq_cons X bytes_empty) V (ws_cons (ws_label (ms (ms (ms mz))) (ms mz) Body Ou Af) L) F U Mem) = ws_run Af (seq_cons X Ou) V L F U Mem"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) @ mEqTr
				(ws_ruleEndBlock (ws_lenOf (ws_consSeq (ws_univ hx) (! seq_emptySeq seq_univ)))) @ ws_runEq
				mEqId (ws_appOne hx) mEqId mEqId mEqId mEqId mEqId))
		# `ctBlockPairOut`: `br 0` out of a block of 2 results keeps the top two operands above the waiting ones
		(theorem F pub ws_muBlockPairOut
			((M B R X Y K N V Body Ou No Af L F U Mem class) (hx #"ws_isSet X") (hy #"ws_isSet Y")
				(hk #"seq_of K N seq_univ") (ho #"seq_of Ou No seq_univ"))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tBr mz) R) (seq_cons X (seq_cons Y K)) V (ws_cons (ws_label mz (ms (ms mz)) Body Ou Af) L) F U Mem) = ws_run Af (seq_cons X (seq_cons Y Ou)) V L F U Mem"
			'(mEqTr (ws_doBr ws_runLive ws_getCode) @ mEqTr (ws_ruleBrBlock (ws_mLen2 hx hy hk)) @ ws_runEq
				mEqId (mEqTr (ws_appEq (ws_takeTwo hx hy hk) mEqId) (ws_appTwo hx hy ho)) mEqId mEqId mEqId
				mEqId mEqId))
		# `ctArgsInOrder`: a callee of `(param i32 i64)` called on the top-first stack `X : Y : K` gets locals `[Y, X]`
		(theorem F pub ws_muArgsInOrder
			((Rs Body Pk X Y K N class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hk #"seq_of K N seq_univ"))
			#"ws_args (ws_func ws_mPair Rs bytes_empty Body Pk) (seq_cons X (seq_cons Y K)) = seq_cons Y (seq_cons X bytes_empty)"
			'(mEqTr
				(ws_appEq
					(mEqTr
						(ws_revEq
							(mEqTr (ws_takeEq mEqId (mEqTr (ws_lenEq ws_getParams) ws_mPairLen))
								(ws_takeTwo hx hy hk))) (ws_revTwo hx hy))
					(mEqTr (ws_repEq (mEqTr (ws_lenEq ws_getLocals) ws_lenEmpty)) ws_repZero))
				(ws_appEmptyR (ws_mPair2 hy hx))))
		# `ctRefundTwo`: `return` of 2 results lands them on the caller's operands and restores the caller's usage `U2`
		(theorem F pub ws_muRefundTwo
			((M B R X Y E Ne V Re Ou No Vs Ls Fs U2 U Mem class) (hx #"ws_isSet X") (hy #"ws_isSet Y")
				(he #"seq_of E Ne seq_univ") (ho #"seq_of Ou No seq_univ"))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tRet mz) R) (seq_cons X (seq_cons Y E)) V mz (ws_cons (ws_frame (ms (ms mz)) Re Ou Vs Ls U2) Fs) U Mem) = ws_run Re (seq_cons X (seq_cons Y Ou)) Vs Ls Fs U2 Mem"
			'(mEqTr (ws_doRet ws_runLive ws_getCode) @ mEqTr ws_ruleRetTop @ mEqTr
				(ws_ruleReturnFrame (ws_mLen2 hx hy he)) @ ws_runEq mEqId
				(mEqTr (ws_appEq (ws_takeTwo hx hy he) mEqId) (ws_appTwo hx hy ho)) mEqId mEqId mEqId mEqId
				mEqId))
		# `ceElse` (results `(i32 i64)`, Peano `(i64 i32)`; only arity matters): condition 0 above `X : Y : K` runs else on `[X, Y]`
		(theorem F pub ws_muElse
			((M B Th El R X Y K N V L F U Mem class) (hx #"ws_isSet X") (hy #"ws_isSet Y")
				(hk #"seq_of K N seq_univ"))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tIf (ws_pr (ws_pr ws_mPair ws_mPair) (ws_pr Th El))) R) (seq_cons mz (seq_cons X (seq_cons Y K))) V L F U Mem) = ws_run El (seq_cons X (seq_cons Y bytes_empty)) V (ws_cons (ws_label mz (ms (ms mz)) El K R) L) F U Mem"
			'(mEqTr (ws_doIf ws_runLive ws_getCode) @ mEqTr
				(ws_ruleIfElse (ws_mSeq2 hx hy hk) (mpbir (ws_leCong ws_mPairLen mEqId) (ws_mLen2 hx hy hk)))
				@ ws_runEq mEqId (mEqTr (ws_takeEq mEqId ws_mPairLen) (ws_takeTwo hx hy hk)) mEqId
				(ws_prEq
					(ws_labelEq mEqId ws_mPairLen mEqId
						(mEqTr (ws_dropEq mEqId ws_mPairLen) (ws_dropTwo hy hk)) mEqId) mEqId) mEqId mEqId
				mEqId))
		# `ceThen`: the same `if` on condition 2 runs the then arm
		(theorem F pub ws_muThen
			((M B Th El R X Y K N V L F U Mem class) (hx #"ws_isSet X") (hy #"ws_isSet Y")
				(hk #"seq_of K N seq_univ"))
			#"ws_next M B (ws_run (ws_cons (ws_inst ws_tIf (ws_pr (ws_pr ws_mPair ws_mPair) (ws_pr Th El))) R) (seq_cons (ms (ms mz)) (seq_cons X (seq_cons Y K))) V L F U Mem) = ws_run Th (seq_cons X (seq_cons Y bytes_empty)) V (ws_cons (ws_label mz (ms (ms mz)) Th K R) L) F U Mem"
			'(mEqTr (ws_doIf ws_runLive ws_getCode) @ mEqTr
				(ws_ruleIfThen (ws_natSet (pSuccNat (pSuccNat pZeroNat))) (pPeano1 (pSuccNat pZeroNat))
					(ws_mSeq2 hx hy hk) (mpbir (ws_leCong ws_mPairLen mEqId) (ws_mLen2 hx hy hk))) @ ws_runEq
				mEqId (mEqTr (ws_takeEq mEqId ws_mPairLen) (ws_takeTwo hx hy hk)) mEqId
				(ws_prEq
					(ws_labelEq mEqId ws_mPairLen mEqId
						(mEqTr (ws_dropEq mEqId ws_mPairLen) (ws_dropTwo hy hk)) mEqId) mEqId) mEqId mEqId
				mEqId))))
