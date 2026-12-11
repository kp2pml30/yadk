# Transpiled once from R2.2-zf.2a/tests/tests.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.2a tests tests)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.2a run host) F) R2.2-zf.2a/run/host:)
		(prefix (only (R2.2-zf.1b tests numbers) F) R2.2-zf.1b/tests/numbers:))
	(export F)
	(begin
		(define F (unit "R2.2-zf.2a/tests/tests"))
		(import-unit F R2.2-zf.2a/run/host:F)
		(import-unit F R2.2-zf.1b/tests/numbers:F)
		# Data `[0, 1]` on one page; immediates `(align 0, offset 0)` and `(align 0, offset 1)`
		(def F ws_dtArg () class #"ws_pr mz mz")
		(def F ws_dtWide () class #"ws_pr mz u1")
		(def F ws_dtBytes () class #"seq_cons mz (seq_cons u1 bytes_empty)")
		(def F ws_dtMod () class #"ws_module bytes_empty (ms mz) (ms mz) ws_dtBytes")
		(def F ws_dtOct () class #"ws_image ws_dtBytes (ws_memSize ws_dtMod)")
		(def F ws_dtMem () class #"ws_memory (ms mz) ws_dtOct")
		(def F ws_dtStored () class #"ws_memory (ms mz) (ws_store1 ws_dtOct mz u1)")
		# One instruction on stack `K` and memory `Mem`, and the configuration after it
		(def F ws_dtRun ((O I K Mem class)) class
			#"ws_run (ws_cons (ws_inst O I) mz) K bytes_empty mz mz mz Mem")
		(def F ws_dtEnd ((K Mem class)) class #"ws_run mz K bytes_empty mz mz mz Mem")
		(theorem F ws_atCatL ((A N B M V W I class))
			#"seq_of A N V -> seq_of B M W -> pNat I -> paLT I N -> ws_at (bytes_cat A N B) I = ws_at A I"
			(fresh
				'(exp @ exp @ exp @ !! opsUseNat i anlr @ Lsyl (bi2i df_cleq) @ !! iald x @ bitrd
					(Lsyl ws_atPt anrr) @ bitr4d
					(!! exeqd c @ aneq1d @ sylc seq_catLeftAt (Lsyl anllr anl)
						(iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl anr anl)))) (Lsyl ws_atPt anrr))))
		(theorem F ws_atCatR ((A N B M V W J I class))
			#"seq_of A N V -> seq_of B M W -> pNat J -> pAdd N J = I -> ws_at (bytes_cat A N B) I = ws_at B J"
			(fresh
				'(exp @ exp @ exp @ !! opsUseNat j anlr @ !! opsUseNat i
					(mpbid (Lsyl bNatCong (Lsyl anr anl))
						(sylc pAddNat (Lsyl seq_nat (Lsyl an3l anl)) (Lsyl anlr anl))) @ Lsyl (bi2i df_cleq) @
					!! iald x @ bitrd (Lsyl ws_atPt anrr) @ bitr4d
					(!! exeqd c @ aneq1d @ Lmpd
						(mEqTrd (Lsyl Taddeq2 (Lsyl anrr anl))
							(mEqTrd (Lsyl anr (Lsyl anl anl)) (opsSym anrr))) @ Lmpd (Lsyl anrl anl) @ sylc
						seq_catRightAt (Lsyl an3l (Lsyl anl anl)) (Lsyl anllr (Lsyl anl anl)))
					(Lsyl ws_atPt (Lsyl anrr anl)))))
		(theorem F ws_repAt0 ((K J class)) #"pNat K -> pNat J -> paLT J K -> ws_at (seq_rep mz K) J = mz"
			(fresh
				'(exp @ exp @ !! opsUseNat j anlr @ !! opsUse e (La1i emptySet) @ mEqTrd
					(Lmpd (Lsyl anrr anl) @ Lmpd
						(Lsyl (bi2i seq_repAt) @ iand
							(iand (Lsyl anrl anl) (mpbird (Lsyl word_ltCongL (Lsyl anrr anl)) (Lsyl anr anll)))
							(Lsyl mZeroBridge anr)) @ Lsyl ws_atVal (Lsyl ws_repSeqZ (Lsyl anl an3l)))
					(Lsyl mZeroBridge anr))))
		(theorem F ws_ltAsym ((A B class)) #"pNat B -> paLT B A -> ~ paLT A B"
			'(exp @ mtd (Lsyl ordIrrefl anl) @ exp @ Lmpd anr @ sylc ordTrans (Lsyl anl anl) (Lsyl anr anl)))
		(theorem F ws_remAt ((T M class) (x set) (bound r set))
			#"x ec. ws_rem T M <-> E. r (finiteNat r /\ paRem T M r /\ x es. r)"
			(fresh '(mBeta @ exeqd @ aneq2d elemEq)))
		(theorem F pub ws_remOf ((T M R class)) #"pNat M -> pNat R -> paRem T M R -> ws_rem T M = R"
			(fresh
				'(exp @ exp @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
					(syl5 (bi1i ws_remAt) @ Lcom12 @ !! eex k @ Lcom12 @ exp @ mpbid
						(Lsyl bCEval @ Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anr) @ Lmpd (Lsyl anlr anl) @
							sylc word_remUnique (Lsyl anll anl) (Lsyl bNatCv (Lsyl anll anr)))
						(Lsyl (bi2i mMember) anrr))
					(exp @ !! opsUseNat e (Lsyl anlr anl) @ Lsyl (bi2i ws_remAt) @ Lsyl (!! iex e) @ iand
						(iand anrl (mpbird (Lsyl word_remCongR anrr) (Lsyl anr (Lsyl anl anl))))
						(Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anrr) (Lsyl anr anl))))))
		(theorem F ws_remSet ((T M class)) #"pNat M -> paLT mz M -> pNat T -> ws_isSet (ws_rem T M)"
			(fresh
				'(exp @ exp @ !! opsUse r (Lmpd anr (sylc word_remTotal anll anlr)) @ mpbird
					(Lsyl ws_isSetCong @ Lmpd (Lsyl anr anr) @ sylc ws_remOf (Lsyl anll anl)
						(Lsyl bNatCv (Lsyl anl anr))) (La1i ws_setSet))))
		(theorem F pub ws_readAfterWrite ((Mem Ea V class))
			#"pNat Ea -> pNat V -> ws_at (ws_store1 Mem Ea V) Ea = ws_rem V word_mod8"
			'(exp @ sylc ws_atWrite (Lsyl (ws_remSet tu100 wasm_zeroLt8) anr) anl))
		(theorem F ws_remSelf ((M class) (h #"pNat M") (lt #"paLT mz M")) #"paRem M M mz"
			'(gWrap mEqId (mEqTr (pAdd0 (pMulNat (pSuccNat pZeroNat) h)) (Dmul11 (La1i h) tru)) lt
				(pSuccNat pZeroNat)))
		# Values of the word operations (R2.2-zf.1a relations) at given operands
		(theorem F ws_add64Read ((bound x y r set) (A B class))
			#"x = A -> y = B -> i64_add x y r -> r = ws_add64 A B"
			(fresh
				'(exp @ exp @ opsAt
					(exp @ sylc i64_addUnique
						(mpbid
							(word_addAtCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl))
								(sylc labelUnique (Lsyl anlr anr) (Lsyl anlr anl)) eqidd) (Lsyl anr anr))
						(Lsyl anr anl))
					(opsPack @ iand
						(iand
							(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
								(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
							(mpbird (word_addAtCong (Lsyl anl anrr) anrl anl) (Lsyl anr (Lsyl anr anrr)))) anl))))
		(theorem F ws_eqzCong ((M class) (a r x s set))
			#"a =s x -> r =s s -> (wasm_eqz M a r <-> wasm_eqz M x s)"
			'(exp @ aneqd (Lsyl word_belowCong anl)
				(oreqd (aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr))
					(aneqd (noteqd (Lsyl bEqSet1 anl)) (Lsyl bEqSet1 anr)))))
		(theorem F ws_eqzRead ((bound x y r set) (M A class) (bound a b c set))
			#"x = A -> y = mz -> wasm_eqz M x r -> r = opsVal A mz a b c (wasm_eqz M a c)"
			'(exp @ exp @ opsAt
				(exp @ sylc wasm_eqzUnique
					(mpbid (sylc ws_eqzCong (sylc labelUnique (Lsyl anll anr) (Lsyl anll anl)) eqidd)
						(Lsyl anr anr)) (Lsyl anr anl))
				(opsPack @ iand
					(iand
						(iand (mpbird (Lsyl bEqSet1 (Lsyl anl anrr)) (Lsyl anll (Lsyl anr anrr)))
							(mpbird (Lsyl bEqSet1 anrl) (Lsyl anlr (Lsyl anr anrr))))
						(mpbird (sylc ws_eqzCong (Lsyl anl anrr) anl) (Lsyl anr (Lsyl anr anrr)))) anl)))
		(theorem F pub ws_dtAdd64Val () #"ws_add64 ws_m64 u1 = mz"
			(fresh
				'(ax_mp tru @ !! opsUseNat x (La1i ws_m64Nat) @ !! opsUseNat y (La1i tu1) @ !! opsUse z
					(La1i emptySet) @ mEqTrd
					(opsSym @ Lmpd
						(iand
							(iand
								(iand (iand (Lsyl anrl anll) (mpbird (Lsyl word_ltCongL (Lsyl anrr anll)) (La1i ws_m64Lt))) (iand (Lsyl anl anlr) (mpbird (Lsyl word_ltCongL (Lsyl anr anlr)) (La1i ws_u1Lt64))))
								(iand (Lsyl finiteZero anr) (mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (La1i wasm_zeroLt64))))
							(mpbird
								(bitrd (Lsyl word_remCongT (mEqTrd (sylc pAddEq (Lsyl anrr anll) (Lsyl anr anlr)) (La1i ws_m64Inc))) (Lsyl word_remCongR (Lsyl mZeroBridge anr)))
								(La1i (ws_remSelf tu10000000000000000 wasm_zeroLt64)))) @ Lmpd (Lsyl anr anlr)
						@ Lsyl ws_add64Read (Lsyl anrr anll)) (Lsyl mZeroBridge anr))))
		(theorem F pub ws_dtEqz64Val () #"ws_eqz64 mz = ms mz"
			(fresh
				'(ax_mp tru @ !! opsUse x (La1i emptySet) @ !! opsUse y (La1i emptySet) @ !! opsUse r
					(La1i (! successorExists x r)) @ mEqTrd
					(opsSym @ Lmpd
						(iand
							(iand (Lsyl finiteZero (Lsyl anr anll))
								(mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge (Lsyl anr anll))) (La1i wasm_zeroLt64)))
							(orld @ iand (Lsyl mZeroBridge (Lsyl anr anll))
								(sylc ws_oneSet (Lsyl anr anll) anr))) @ Lmpd (Lsyl mZeroBridge anlr) @ Lsyl
						ws_eqzRead (Lsyl mZeroBridge (Lsyl anr anll))) (sylc ws_oneSet (Lsyl anr anll) anr))))
		(theorem F pub ws_dtEqz32Val () #"ws_eqz32 u1 = mz"
			(fresh
				'(ax_mp tru @ !! opsUseNat x (La1i tu1) @ !! opsUse y (La1i emptySet) @ !! opsUse r
					(La1i emptySet) @ mEqTrd
					(opsSym @ Lmpd
						(iand
							(iand (Lsyl anrl anll)
								(mpbird (Lsyl word_ltCongL (Lsyl anrr anll)) (La1i ws_u1Lt32)))
							(orrd @ iand
								(mtbird (Lsyl Teqeq1 @ mEqTrd (Lsyl anrr anll) (La1i Tb10)) (La1i (pPeano1 pZeroNat)))
								(Lsyl mZeroBridge anr))) @ Lmpd (Lsyl mZeroBridge anlr) @ Lsyl ws_eqzRead
						(Lsyl anrr anll)) (Lsyl mZeroBridge anr))))
		(theorem F ws_dtSeq1 () #"seq_of (seq_cons u1 bytes_empty) (ms mz) seq_univ"
			'(ws_consSeq (ws_univ (ws_natSet tu1)) (! seq_emptySeq seq_univ)))
		(theorem F ws_dtSeq () #"seq_of ws_dtBytes (ms (ms mz)) seq_univ"
			'(ws_consSeq (ws_univ (ws_natSet pZeroNat)) ws_dtSeq1))
		(theorem F ws_dtSize () #"ws_memSize ws_dtMod = u10000"
			'(mEqTr (pMulEq ws_getPages mEqId) (Dmul11 (La1i tu10000) tru)))
		# The image is the data `[0, 1]` followed by 65534 zero octets
		(theorem F pub ws_dtOctCat () #"ws_dtOct = bytes_cat ws_dtBytes (ms (ms mz)) (seq_rep mz ws_fill)"
			'(ws_catEq mEqId (ws_lenOf ws_dtSeq)
				(ws_repEq @ mEqTr (ws_minusEqN (ws_lenOf ws_dtSeq)) @ ws_minusOf
					(pSuccNat (pSuccNat pZeroNat)) ws_fillNat
					(mEqTr (Taddeq1 ws_two) (mEqTr ws_fillPage (Teqcom ws_dtSize))))))
		(theorem F pub ws_dtAt0 () #"ws_at ws_dtOct mz = mz"
			'(mEqTr (ws_atEq ws_dtOctCat mEqId) @ mEqTr
				(ws_atCatL ws_dtSeq (ws_repSeqZ ws_fillNat) pZeroNat
					(ordTrans pZeroNat (ordLtSuccSelf pZeroNat) (ordLtSuccSelf (pSuccNat pZeroNat))))
				(ws_atCons0 (ws_natSet pZeroNat) ws_dtSeq1)))
		(theorem F pub ws_dtAt1 () #"ws_at ws_dtOct (ms mz) = u1"
			'(mEqTr (ws_atEq ws_dtOctCat mEqId) @ mEqTr
				(ws_atCatL ws_dtSeq (ws_repSeqZ ws_fillNat) (pSuccNat pZeroNat)
					(ordLtSuccSelf (pSuccNat pZeroNat))) @ mEqTr (ws_atConsS pZeroNat ws_dtSeq1)
				(ws_atCons0 (ws_natSet tu1) (! seq_emptySeq seq_univ))))
		(theorem F pub ws_dtAt2 () #"ws_at ws_dtOct (ms (ms mz)) = mz"
			'(mEqTr (ws_atEq ws_dtOctCat mEqId) @ mEqTr
				(ws_atCatR ws_dtSeq (ws_repSeqZ ws_fillNat) pZeroNat (pAdd0 (pSuccNat (pSuccNat pZeroNat))))
				(ws_repAt0 ws_fillNat pZeroNat ws_zeroLtFill)))
		(theorem F ws_dtEa0 () #"ws_ea mz ws_dtArg = mz"
			'(mEqTr (pAddEq mEqId ws_sndPr) (pAdd0 pZeroNat)))
		(theorem F ws_dtEa1 () #"ws_ea (ms mz) ws_dtArg = ms mz"
			'(mEqTr (pAddEq mEqId ws_sndPr) (pAdd0 (pSuccNat pZeroNat))))
		(theorem F pub ws_dtHighEA () #"ws_ea ws_m32 ws_dtWide = wasm_mod32"
			'(mEqTr (pAddEq mEqId ws_sndPr) ws_m32Inc))
		(theorem F ws_dtPg ((Oct class)) #"pMul (ws_mPages (ws_memory (ms mz) Oct)) ws_page = u10000"
			'(mEqTr (pMulEq ws_getMPages mEqId) (Dmul11 (La1i tu10000) tru)))
		(theorem F ws_dtIn ((Oct E F class) (e #"E = F") (h #"paLT F u10000"))
			#"ws_in (ws_mPages (ws_memory (ms mz) Oct)) E"
			'(mpbir (bitr (ws_inCong e) (ordLtCongR ws_dtPg)) h))
		(theorem F pub ws_dtHighOut () #"~ ws_in (ws_mPages ws_dtMem) (ws_ea ws_m32 ws_dtWide)"
			'(mtbir (bitr (ws_inCong ws_dtHighEA) (ordLtCongR ws_dtPg)) (ws_ltAsym tu10000 ws_pageLt32)))
		# Memory witnesses: nonempty initialization, store / readback, `memory.size`, traps at `0xffffffff + 1`
		(theorem F pub ws_dtLoadHit ((B class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tLoad ws_dtArg (seq_cons (ms mz) bytes_empty) ws_dtMem) = ws_dtEnd (seq_cons u1 bytes_empty) ws_dtMem"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoadHit (ws_natSet (pSuccNat pZeroNat)) (! seq_emptySeq seq_univ)
					(ws_dtIn ws_dtEa1 ws_oneLtPage)) @ ws_runEq mEqId
				(seq_consCongX (mEqTr (ws_atEq ws_getMBytes ws_dtEa1) ws_dtAt1)) mEqId mEqId mEqId mEqId mEqId))
		(theorem F pub ws_dtLoadZero ((B class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tLoad ws_dtArg (seq_cons (ms (ms mz)) bytes_empty) ws_dtMem) = ws_dtEnd (seq_cons mz bytes_empty) ws_dtMem"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoadHit (ws_natSet (pSuccNat (pSuccNat pZeroNat))) (! seq_emptySeq seq_univ)
					(ws_dtIn (mEqTr (pAddEq mEqId ws_sndPr) (pAdd0 (pSuccNat (pSuccNat pZeroNat))))
						(mpbir (word_ltCongL ws_two) ws_twoLtPage))) @ ws_runEq mEqId
				(seq_consCongX
					(mEqTr
						(ws_atEq ws_getMBytes
							(mEqTr (pAddEq mEqId ws_sndPr) (pAdd0 (pSuccNat (pSuccNat pZeroNat))))) ws_dtAt2))
				mEqId mEqId mEqId mEqId mEqId))
		(theorem F pub ws_dtStoreHit ((B class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tStore ws_dtArg (seq_cons u1 (seq_cons mz bytes_empty)) ws_dtMem) = ws_dtEnd bytes_empty ws_dtStored"
			'(mEqTr (ws_doStore ws_runLive ws_getCode) @ mEqTr
				(ws_ruleStoreHit (ws_natSet pZeroNat) (ws_natSet tu1) (! seq_emptySeq seq_univ)
					(ws_dtIn ws_dtEa0 ws_zeroLtPage)) @ ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId
				(ws_memoryEq ws_getMPages (ws_store1Eq ws_getMBytes ws_dtEa0 mEqId))))
		(theorem F pub ws_dtReload ((B class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tLoad ws_dtArg (seq_cons mz bytes_empty) ws_dtStored) = ws_dtEnd (seq_cons u1 bytes_empty) ws_dtStored"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoadHit (ws_natSet pZeroNat) (! seq_emptySeq seq_univ)
					(ws_dtIn ws_dtEa0 ws_zeroLtPage)) @ ws_runEq mEqId
				(seq_consCongX @ mEqTr (ws_atEq ws_getMBytes ws_dtEa0) @ mEqTr
					(ws_readAfterWrite pZeroNat tu1) (ws_remOf tu100 tu1 (word_remSmall tu100 tu1 ws_u1Lt8)))
				mEqId mEqId mEqId mEqId mEqId))
		(theorem F pub ws_dtLoadMiss ((B class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tLoad ws_dtWide (seq_cons ws_m32 bytes_empty) ws_dtMem) = ws_bounds ws_dtMem"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode)
				(ws_ruleLoadMiss (ws_natSet ws_m32Nat) (! seq_emptySeq seq_univ) ws_dtHighOut)))
		(theorem F pub ws_dtStoreMiss ((B class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tStore ws_dtWide (seq_cons u1 (seq_cons ws_m32 bytes_empty)) ws_dtMem) = ws_bounds ws_dtMem"
			'(mEqTr (ws_doStore ws_runLive ws_getCode)
				(ws_ruleStoreMiss (ws_natSet ws_m32Nat) (! seq_emptySeq seq_univ) ws_dtHighOut)))
		(theorem F pub ws_dtSize1 ((B class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tSize mz bytes_empty ws_dtMem) = ws_dtEnd (seq_cons (ms mz) bytes_empty) ws_dtMem"
			'(mEqTr (ws_doSize ws_runLive ws_getCode) @ mEqTr ws_ruleSize
				(ws_runEq mEqId (seq_consCongX ws_getMPages) mEqId mEqId mEqId mEqId mEqId)))
		# Arithmetic witnesses: i64 wraparound, eqz of both widths
		(theorem F pub ws_dt64Edge ((B Mem class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tA64 mz (seq_cons u1 (seq_cons ws_m64 bytes_empty)) Mem) = ws_dtEnd (seq_cons mz bytes_empty) Mem"
			'(mEqTr (ws_doA64 ws_runLive ws_getCode) @ mEqTr
				(ws_ruleA64 (ws_natSet ws_m64Nat) (ws_natSet tu1) (! seq_emptySeq seq_univ)) @ ws_runEq mEqId
				(seq_consCongX ws_dtAdd64Val) mEqId mEqId mEqId mEqId mEqId))
		(theorem F pub ws_dtEqzZero64 ((B Mem class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tZ64 mz (seq_cons mz bytes_empty) Mem) = ws_dtEnd (seq_cons (ms mz) bytes_empty) Mem"
			'(mEqTr (ws_doZ64 ws_runLive ws_getCode) @ mEqTr
				(ws_ruleZ64 (ws_natSet pZeroNat) (! seq_emptySeq seq_univ)) @ ws_runEq mEqId
				(seq_consCongX ws_dtEqz64Val) mEqId mEqId mEqId mEqId mEqId))
		(theorem F pub ws_dtEqzOne32 ((B Mem class))
			#"ws_next ws_dtMod B (ws_dtRun ws_tZ32 mz (seq_cons u1 bytes_empty) Mem) = ws_dtEnd (seq_cons mz bytes_empty) Mem"
			'(mEqTr (ws_doZ32 ws_runLive ws_getCode) @ mEqTr
				(ws_ruleZ32 (ws_natSet tu1) (! seq_emptySeq seq_univ)) @ ws_runEq mEqId
				(seq_consCongX ws_dtEqz32Val) mEqId mEqId mEqId mEqId mEqId))))
