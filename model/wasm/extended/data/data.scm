# Transpiled once from R2.2-zf.2a/data/data.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended data data)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm extended core syntax) F) model/wasm/extended/core/syntax:)
		(prefix (only (model wasm test numbers) F) model/wasm/test/numbers:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/data/data"))
		(import-unit F model/wasm/extended/core/syntax:F)
		(import-unit F model/wasm/test/numbers:F)
		# Current instruction of a configuration: tag, immediate, remaining code
		(def F ws_op ((S class)) class #"ws_fst (ws_fst (ws_code S))")
		(def F ws_imm ((S class)) class #"ws_snd (ws_fst (ws_code S))")
		(def F ws_rest ((S class)) class #"ws_snd (ws_code S)")
		# Top and second operand (stacks are top first)
		(def F ws_v0 ((S class)) class #"ws_at (ws_stack S) mz")
		(def F ws_v1 ((S class)) class #"ws_at (ws_stack S) (ms mz)")
		# i32 / i64 operations: the values of the relations `i32_add` etc. (unsigned representatives below `2^w`; out of range there is no value, the empty class)
		(def F ws_add32 ((A B class) (dummy a b c set)) class #"opsVal A B a b c (i32_add a b c)")
		(def F ws_add64 ((A B class) (dummy a b c set)) class #"opsVal A B a b c (i64_add a b c)")
		(def F ws_sub32 ((A B class) (dummy a b c set)) class #"opsVal A B a b c (i32_sub a b c)")
		(def F ws_sub64 ((A B class) (dummy a b c set)) class #"opsVal A B a b c (i64_sub a b c)")
		(def F ws_eq32 ((A B class) (dummy a b c set)) class #"opsVal A B a b c (i32_eq a b c)")
		(def F ws_eq64 ((A B class) (dummy a b c set)) class #"opsVal A B a b c (i64_eq a b c)")
		(def F ws_eqz32 ((A class) (dummy a b c set)) class #"opsVal A mz a b c (i32_eqz a c)")
		(def F ws_eqz64 ((A class) (dummy a b c set)) class #"opsVal A mz a b c (i64_eqz a c)")
		# Memory of `65536`-octet pages; effective address `address + offset` is a natural, no wrapping
		(def F ws_page () class #"u10000")
		(def F ws_ea ((A Imm class)) class #"pAdd A (ws_snd Imm)")
		(def F ws_in ((Pages Ea class)) wff #"paLT Ea (pMul Pages ws_page)")
		# `A <= B` on naturals
		(def F ws_le ((A B class)) wff #"paLT A (ms B)")
		# `T mod M`; `store8` writes the low octet
		(def F ws_rem ((T M class) (dummy r x set)) class
			#"{x | E. r (finiteNat r /\ paRem T M r /\ x es. r)}")
		(def F ws_store1 ((Mem Ea X class)) class
			#"seq_write Mem Ea (bytes_one (ws_rem X word_mod8)) (ms mz)")
		# Data steps (wg-3.0 4.3-execution): push the immediate, replace the top one or two operands, locals, memory
		(def F ws_cConst ((S class)) class
			#"ws_run (ws_rest S) (seq_cons (ws_imm S) (ws_stack S)) (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_mem S)")
		(def F ws_cUn ((X S class)) class
			#"ws_run (ws_rest S) (seq_cons X (ws_pop (ws_stack S))) (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_mem S)")
		(def F ws_cBin ((X S class)) class
			#"ws_run (ws_rest S) (seq_cons X (ws_pop (ws_pop (ws_stack S)))) (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_mem S)")
		(def F ws_cGet ((S class)) class
			#"ws_run (ws_rest S) (seq_cons (ws_at (ws_vars S) (ws_imm S)) (ws_stack S)) (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_mem S)")
		(def F ws_cSet ((S class)) class
			#"ws_run (ws_rest S) (ws_pop (ws_stack S)) (seq_write (ws_vars S) (ws_imm S) (bytes_one (ws_v0 S)) (ms mz)) (ws_labels S) (ws_frames S) (ws_used S) (ws_mem S)")
		# Bounds are those of the current page count of the memory instance
		(def F ws_cLoad ((S class)) class
			#"ws_if (ws_in (ws_mPages (ws_mem S)) (ws_ea (ws_v0 S) (ws_imm S))) (ws_cUn (ws_at (ws_mBytes (ws_mem S)) (ws_ea (ws_v0 S) (ws_imm S))) S) (ws_bounds (ws_mem S))")
		(def F ws_cStore ((S class)) class
			#"ws_if (ws_in (ws_mPages (ws_mem S)) (ws_ea (ws_v1 S) (ws_imm S))) (ws_run (ws_rest S) (ws_pop (ws_pop (ws_stack S))) (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_memory (ws_mPages (ws_mem S)) (ws_store1 (ws_mBytes (ws_mem S)) (ws_ea (ws_v1 S) (ws_imm S)) (ws_v0 S)))) (ws_bounds (ws_mem S))")
		(def F ws_cSize ((S class)) class
			#"ws_run (ws_rest S) (seq_cons (ws_mPages (ws_mem S)) (ws_stack S)) (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_mem S)")
		# WF1.4 `memory.grow`: `D` more zero pages unless the natural sum exceeds the declared maximum; pushes the old
		# page count, or `2^32 - 1` with the memory unchanged
		(def F ws_grown ((Mem D class)) class
			#"ws_memory (pAdd (ws_mPages Mem) D) (ws_app (ws_mBytes Mem) (seq_rep mz (pMul D ws_page)))")
		(def F ws_cGrow ((M S class)) class
			#"ws_if (ws_stack S = bytes_empty) (ws_bad (ws_mem S)) (ws_if (ws_le (pAdd (ws_mPages (ws_mem S)) (ws_v0 S)) (ws_maxPages M)) (ws_run (ws_rest S) (seq_cons (ws_mPages (ws_mem S)) (ws_pop (ws_stack S))) (ws_vars S) (ws_labels S) (ws_frames S) (ws_used S) (ws_grown (ws_mem S) (ws_v0 S))) (ws_cUn ws_m32 S))")
		(theorem F pub ws_opOf ((S O I R class)) #"ws_code S = ws_cons (ws_inst O I) R -> ws_op S = O"
			'(mEqTrd (Lsyl ws_fstEq (mEqTrd ws_fstEq (La1i ws_fstPr))) (La1i ws_fstPr)))
		(theorem F pub ws_immOf ((S O I R class)) #"ws_code S = ws_cons (ws_inst O I) R -> ws_imm S = I"
			'(mEqTrd (Lsyl ws_sndEq (mEqTrd ws_fstEq (La1i ws_fstPr))) (La1i ws_sndPr)))
		(theorem F pub ws_restOf ((S O I R class)) #"ws_code S = ws_cons (ws_inst O I) R -> ws_rest S = R"
			'(mEqTrd ws_sndEq (La1i ws_sndPr)))
		(theorem F ws_getOpR ((O I R K V L F U Mem class))
			#"ws_op (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = O"
			'(ws_opOf ws_getCode))
		(theorem F ws_getImmR ((O I R K V L F U Mem class))
			#"ws_imm (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = I"
			'(ws_immOf ws_getCode))
		(theorem F ws_getRestR ((O I R K V L F U Mem class))
			#"ws_rest (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = R"
			'(ws_restOf ws_getCode))
		(theorem F ws_winEq ((A B K class) (i set)) #"A = B -> (seq_win A K i <-> seq_win B K i)"
			'(!! exeqd aux1 @ aneq2d @ Teqeq1d @ Lsyl Taddeq1 Lid))
		(theorem F pub ws_writeEq ((S A W T B X K class))
			#"S = T -> A = B -> W = X -> seq_write S A W K = seq_write T B X K"
			'(exp @ exp @ !! mAbsCond aux1 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq2d @ oreqd
				(!! exeqd aux2 @ aneqd (aneq2d @ Teqeq1d @ Lsyl Taddeq1 (Lsyl anr anl)) (Lsyl seq_edgeCong anr))
				(aneqd (noteqd @ Lsyl ws_winEq (Lsyl anr anl)) (Lsyl seq_edgeCong (Lsyl anl anl)))))
		(theorem F pub ws_remEq ((T U M class)) #"T = U -> ws_rem T M = ws_rem U M"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ aneq1d @ aneq2d word_remCongT))
		(theorem F pub ws_store1Eq ((Mem Ea X Mem2 Eb Y class))
			#"Mem = Mem2 -> Ea = Eb -> X = Y -> ws_store1 Mem Ea X = ws_store1 Mem2 Eb Y"
			'(exp @ exp @ Lmpd (Lsyl seq_oneCong @ Lsyl ws_remEq anr)
				(sylc ws_writeEq (Lsyl anl anl) (Lsyl anr anl))))
		(theorem F pub ws_eaEq ((A I B J class)) #"A = B -> I = J -> ws_ea A I = ws_ea B J"
			'(exp @ sylc pAddEq anl (Lsyl ws_sndEq anr)))
		(theorem F pub ws_inCong ((P E F class)) #"E = F -> (ws_in P E <-> ws_in P F)"
			'word_ltCongL)
		(theorem F pub ws_leCong ((A B C D class)) #"A = C -> B = D -> (ws_le A B <-> ws_le C D)"
			'(exp @ bitrd (Lsyl word_ltCongL anl) (Lsyl ordLtCongR (Lsyl Tsuceq anr))))
		(theorem F pub ws_memoryEq ((P Oct Q Oct2 class))
			#"P = Q -> Oct = Oct2 -> ws_memory P Oct = ws_memory Q Oct2"
			'ws_prEq)
		# Operands of a configuration whose stack is `B : A : K`
		(theorem F ws_stkV0
			((C B A K V L F U Mem N class) (ha #"ws_isSet A") (hb #"ws_isSet B") (hk #"seq_of K N seq_univ"))
			#"ws_v0 (ws_run C (seq_cons B (seq_cons A K)) V L F U Mem) = B"
			'(mEqTr (ws_atEq ws_getStack mEqId) (ws_atCons0 hb (ws_consSeq (ws_univ ha) hk))))
		(theorem F ws_stkV1 ((C B A K V L F U Mem N class) (ha #"ws_isSet A") (hk #"seq_of K N seq_univ"))
			#"ws_v1 (ws_run C (seq_cons B (seq_cons A K)) V L F U Mem) = A"
			'(mEqTr (ws_atEq ws_getStack mEqId) @ mEqTr (ws_atConsS pZeroNat (ws_consSeq (ws_univ ha) hk))
				(ws_atCons0 ha hk)))
		(theorem F ws_stkPop2 ((C B A K V L F U Mem N class) (ha #"ws_isSet A") (hk #"seq_of K N seq_univ"))
			#"ws_pop (ws_pop (ws_stack (ws_run C (seq_cons B (seq_cons A K)) V L F U Mem))) = K"
			'(mEqTr (ws_popEq @ mEqTr (ws_popEq ws_getStack) (ws_popCons (ws_consSeq (ws_univ ha) hk)))
				(ws_popCons hk)))
		(theorem F ws_stkV0One ((C B K V L F U Mem N class) (hb #"ws_isSet B") (hk #"seq_of K N seq_univ"))
			#"ws_v0 (ws_run C (seq_cons B K) V L F U Mem) = B"
			'(mEqTr (ws_atEq ws_getStack mEqId) (ws_atCons0 hb hk)))
		(theorem F ws_stkPop1 ((C B K V L F U Mem N class) (hk #"seq_of K N seq_univ"))
			#"ws_pop (ws_stack (ws_run C (seq_cons B K) V L F U Mem)) = K"
			'(mEqTr (ws_popEq ws_getStack) (ws_popCons hk)))
		# Numeric cases: `b : a : k` becomes `op(a, b) : k`; eq and eqz push an i32 boolean
		(def F ws_cA32 ((S class)) class #"ws_cBin (ws_add32 (ws_v1 S) (ws_v0 S)) S")
		(def F ws_cA64 ((S class)) class #"ws_cBin (ws_add64 (ws_v1 S) (ws_v0 S)) S")
		(def F ws_cS32 ((S class)) class #"ws_cBin (ws_sub32 (ws_v1 S) (ws_v0 S)) S")
		(def F ws_cS64 ((S class)) class #"ws_cBin (ws_sub64 (ws_v1 S) (ws_v0 S)) S")
		(def F ws_cE32 ((S class)) class #"ws_cBin (ws_eq32 (ws_v1 S) (ws_v0 S)) S")
		(def F ws_cE64 ((S class)) class #"ws_cBin (ws_eq64 (ws_v1 S) (ws_v0 S)) S")
		(def F ws_cZ32 ((S class)) class #"ws_cUn (ws_eqz32 (ws_v0 S)) S")
		(def F ws_cZ64 ((S class)) class #"ws_cUn (ws_eqz64 (ws_v0 S)) S")
		(theorem F ws_ruleBin
			((X Y O I R B A K V L F U Mem N class) (ha #"ws_isSet A") (hk #"seq_of K N seq_univ") (e #"X = Y"))
			#"ws_cBin X (ws_run (ws_cons (ws_inst O I) R) (seq_cons B (seq_cons A K)) V L F U Mem) = ws_run R (seq_cons Y K) V L F U Mem"
			'(ws_runEq ws_getRestR (mEqTr (seq_consCongX e) (seq_consCong (ws_stkPop2 ha hk))) ws_getVars
				ws_getLabels ws_getFrames ws_getUsed ws_getMem))
		(theorem F ws_ruleUn ((X Y O I R B K V L F U Mem N class) (hk #"seq_of K N seq_univ") (e #"X = Y"))
			#"ws_cUn X (ws_run (ws_cons (ws_inst O I) R) (seq_cons B K) V L F U Mem) = ws_run R (seq_cons Y K) V L F U Mem"
			'(ws_runEq ws_getRestR (mEqTr (seq_consCongX e) (seq_consCong (ws_stkPop1 hk))) ws_getVars
				ws_getLabels ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_ruleConst ((O I R K V L F U Mem class))
			#"ws_cConst (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_run R (seq_cons I K) V L F U Mem"
			'(ws_runEq ws_getRestR (mEqTr (seq_consCongX ws_getImmR) (seq_consCong ws_getStack)) ws_getVars
				ws_getLabels ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_ruleA32
			((O I R B A K V L F U Mem N class) (ha #"ws_isSet A") (hb #"ws_isSet B")
				(hk #"seq_of K N seq_univ"))
			#"ws_cA32 (ws_run (ws_cons (ws_inst O I) R) (seq_cons B (seq_cons A K)) V L F U Mem) = ws_run R (seq_cons (ws_add32 A B) K) V L F U Mem"
			'(ws_ruleBin ha hk (!! opsCong aux1 aux2 aux3 (ws_stkV1 ha hk) (ws_stkV0 ha hb hk))))
		(theorem F pub ws_ruleA64
			((O I R B A K V L F U Mem N class) (ha #"ws_isSet A") (hb #"ws_isSet B")
				(hk #"seq_of K N seq_univ"))
			#"ws_cA64 (ws_run (ws_cons (ws_inst O I) R) (seq_cons B (seq_cons A K)) V L F U Mem) = ws_run R (seq_cons (ws_add64 A B) K) V L F U Mem"
			'(ws_ruleBin ha hk (!! opsCong aux1 aux2 aux3 (ws_stkV1 ha hk) (ws_stkV0 ha hb hk))))
		(theorem F pub ws_ruleS32
			((O I R B A K V L F U Mem N class) (ha #"ws_isSet A") (hb #"ws_isSet B")
				(hk #"seq_of K N seq_univ"))
			#"ws_cS32 (ws_run (ws_cons (ws_inst O I) R) (seq_cons B (seq_cons A K)) V L F U Mem) = ws_run R (seq_cons (ws_sub32 A B) K) V L F U Mem"
			'(ws_ruleBin ha hk (!! opsCong aux1 aux2 aux3 (ws_stkV1 ha hk) (ws_stkV0 ha hb hk))))
		(theorem F pub ws_ruleS64
			((O I R B A K V L F U Mem N class) (ha #"ws_isSet A") (hb #"ws_isSet B")
				(hk #"seq_of K N seq_univ"))
			#"ws_cS64 (ws_run (ws_cons (ws_inst O I) R) (seq_cons B (seq_cons A K)) V L F U Mem) = ws_run R (seq_cons (ws_sub64 A B) K) V L F U Mem"
			'(ws_ruleBin ha hk (!! opsCong aux1 aux2 aux3 (ws_stkV1 ha hk) (ws_stkV0 ha hb hk))))
		(theorem F pub ws_ruleE32
			((O I R B A K V L F U Mem N class) (ha #"ws_isSet A") (hb #"ws_isSet B")
				(hk #"seq_of K N seq_univ"))
			#"ws_cE32 (ws_run (ws_cons (ws_inst O I) R) (seq_cons B (seq_cons A K)) V L F U Mem) = ws_run R (seq_cons (ws_eq32 A B) K) V L F U Mem"
			'(ws_ruleBin ha hk (!! opsCong aux1 aux2 aux3 (ws_stkV1 ha hk) (ws_stkV0 ha hb hk))))
		(theorem F pub ws_ruleE64
			((O I R B A K V L F U Mem N class) (ha #"ws_isSet A") (hb #"ws_isSet B")
				(hk #"seq_of K N seq_univ"))
			#"ws_cE64 (ws_run (ws_cons (ws_inst O I) R) (seq_cons B (seq_cons A K)) V L F U Mem) = ws_run R (seq_cons (ws_eq64 A B) K) V L F U Mem"
			'(ws_ruleBin ha hk (!! opsCong aux1 aux2 aux3 (ws_stkV1 ha hk) (ws_stkV0 ha hb hk))))
		(theorem F pub ws_ruleZ32
			((O I R B K V L F U Mem N class) (hb #"ws_isSet B") (hk #"seq_of K N seq_univ"))
			#"ws_cZ32 (ws_run (ws_cons (ws_inst O I) R) (seq_cons B K) V L F U Mem) = ws_run R (seq_cons (ws_eqz32 B) K) V L F U Mem"
			'(ws_ruleUn hk (!! opsCong aux1 aux2 aux3 (ws_stkV0One hb hk) mEqId)))
		(theorem F pub ws_ruleZ64
			((O I R B K V L F U Mem N class) (hb #"ws_isSet B") (hk #"seq_of K N seq_univ"))
			#"ws_cZ64 (ws_run (ws_cons (ws_inst O I) R) (seq_cons B K) V L F U Mem) = ws_run R (seq_cons (ws_eqz64 B) K) V L F U Mem"
			'(ws_ruleUn hk (!! opsCong aux1 aux2 aux3 (ws_stkV0One hb hk) mEqId)))
		(theorem F pub ws_ruleGet ((O I R K V L F U Mem class))
			#"ws_cGet (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_run R (seq_cons (ws_at V I) K) V L F U Mem"
			'(ws_runEq ws_getRestR
				(mEqTr (seq_consCongX (ws_atEq ws_getVars ws_getImmR)) (seq_consCong ws_getStack)) ws_getVars
				ws_getLabels ws_getFrames ws_getUsed ws_getMem))
		(theorem F pub ws_ruleSet
			((O I R B K V L F U Mem N class) (hb #"ws_isSet B") (hk #"seq_of K N seq_univ"))
			#"ws_cSet (ws_run (ws_cons (ws_inst O I) R) (seq_cons B K) V L F U Mem) = ws_run R K (seq_write V I (bytes_one B) (ms mz)) L F U Mem"
			'(ws_runEq ws_getRestR (ws_stkPop1 hk)
				(ws_writeEq ws_getVars ws_getImmR (seq_oneCong (ws_stkV0One hb hk))) ws_getLabels ws_getFrames
				ws_getUsed ws_getMem))
		(theorem F pub ws_ruleSize ((O I R K V L F U Mem class))
			#"ws_cSize (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = ws_run R (seq_cons (ws_mPages Mem) K) V L F U Mem"
			'(ws_runEq ws_getRestR (mEqTr (seq_consCongX (ws_fstEq ws_getMem)) (seq_consCong ws_getStack))
				ws_getVars ws_getLabels ws_getFrames ws_getUsed ws_getMem))
		(theorem F ws_inEq ((P Q E F class)) #"P = Q -> E = F -> (ws_in P E <-> ws_in Q F)"
			'(exp @ bitrd (Lsyl word_ltCongL anr) (Lsyl ordLtCongR (sylc pMulEq anl (La1i mEqId)))))
		(theorem F ws_inMemOf
			((O I R K V L F U Mem B class) (e #"ws_v0 (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = B"))
			#"ws_in (ws_mPages (ws_mem (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem))) (ws_ea (ws_v0 (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem)) (ws_imm (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem))) <-> ws_in (ws_mPages Mem) (ws_ea B I)"
			'(ws_inEq (ws_fstEq ws_getMem) (ws_eaEq e ws_getImmR)))
		(theorem F ws_inMemOf1
			((O I R K V L F U Mem A class) (e #"ws_v1 (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem) = A"))
			#"ws_in (ws_mPages (ws_mem (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem))) (ws_ea (ws_v1 (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem)) (ws_imm (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem))) <-> ws_in (ws_mPages Mem) (ws_ea A I)"
			'(ws_inEq (ws_fstEq ws_getMem) (ws_eaEq e ws_getImmR)))
		(theorem F pub ws_ruleLoadHit
			((O I R B K V L F U Mem N class) (hb #"ws_isSet B") (hk #"seq_of K N seq_univ")
				(h #"ws_in (ws_mPages Mem) (ws_ea B I)"))
			#"ws_cLoad (ws_run (ws_cons (ws_inst O I) R) (seq_cons B K) V L F U Mem) = ws_run R (seq_cons (ws_at (ws_mBytes Mem) (ws_ea B I)) K) V L F U Mem"
			'(mEqTr (ws_ifT (mpbir (ws_inMemOf (ws_stkV0One hb hk)) h))
				(ws_ruleUn hk (ws_atEq (ws_sndEq ws_getMem) (ws_eaEq (ws_stkV0One hb hk) ws_getImmR)))))
		(theorem F pub ws_ruleLoadMiss
			((O I R B K V L F U Mem N class) (hb #"ws_isSet B") (hk #"seq_of K N seq_univ")
				(h #"~ ws_in (ws_mPages Mem) (ws_ea B I)"))
			#"ws_cLoad (ws_run (ws_cons (ws_inst O I) R) (seq_cons B K) V L F U Mem) = ws_bounds Mem"
			'(mEqTr (ws_ifF (mtbir (ws_inMemOf (ws_stkV0One hb hk)) h)) (ws_prEq mEqId ws_getMem)))
		(theorem F pub ws_ruleStoreHit
			((O I R B A K V L F U Mem N class) (ha #"ws_isSet A") (hb #"ws_isSet B")
				(hk #"seq_of K N seq_univ") (h #"ws_in (ws_mPages Mem) (ws_ea A I)"))
			#"ws_cStore (ws_run (ws_cons (ws_inst O I) R) (seq_cons B (seq_cons A K)) V L F U Mem) = ws_run R K V L F U (ws_memory (ws_mPages Mem) (ws_store1 (ws_mBytes Mem) (ws_ea A I) B))"
			'(mEqTr (ws_ifT (mpbir (ws_inMemOf1 (ws_stkV1 ha hk)) h))
				(ws_runEq ws_getRestR (ws_stkPop2 ha hk) ws_getVars ws_getLabels ws_getFrames ws_getUsed
					(ws_memoryEq (ws_fstEq ws_getMem)
						(ws_store1Eq (ws_sndEq ws_getMem) (ws_eaEq (ws_stkV1 ha hk) ws_getImmR)
							(ws_stkV0 ha hb hk))))))
		(theorem F pub ws_ruleStoreMiss
			((O I R B A K V L F U Mem N class) (ha #"ws_isSet A") (hk #"seq_of K N seq_univ")
				(h #"~ ws_in (ws_mPages Mem) (ws_ea A I)"))
			#"ws_cStore (ws_run (ws_cons (ws_inst O I) R) (seq_cons B (seq_cons A K)) V L F U Mem) = ws_bounds Mem"
			'(mEqTr (ws_ifF (mtbir (ws_inMemOf1 (ws_stkV1 ha hk)) h)) (ws_prEq mEqId ws_getMem)))
		(theorem F pub ws_ruleGrowEmpty ((M O I R V L F U Mem class))
			#"ws_cGrow M (ws_run (ws_cons (ws_inst O I) R) bytes_empty V L F U Mem) = ws_bad Mem"
			'(mEqTr (ws_ifT ws_getStack) (ws_prEq mEqId ws_getMem)))
		(theorem F pub ws_repEq ((X N M class)) #"N = M -> seq_rep X N = seq_rep X M"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ aneq2d @ aneq1d @ aneq2d ordLtCongR))
		(theorem F pub ws_grownEq ((Mem D Mem2 E class))
			#"Mem = Mem2 -> D = E -> ws_grown Mem D = ws_grown Mem2 E"
			'(exp @ sylc ws_prEq (sylc pAddEq (Lsyl ws_fstEq anl) anr)
				(sylc ws_appEq (Lsyl ws_sndEq anl) (Lsyl ws_repEq (sylc pMulEq anr (La1i mEqId))))))
		(theorem F pub ws_ruleGrowOk
			((M O I R D K V L F U Mem N class) (hd #"ws_isSet D") (hk #"seq_of K N seq_univ")
				(h #"ws_le (pAdd (ws_mPages Mem) D) (ws_maxPages M)"))
			#"ws_cGrow M (ws_run (ws_cons (ws_inst O I) R) (seq_cons D K) V L F U Mem) = ws_run R (seq_cons (ws_mPages Mem) K) V L F U (ws_grown Mem D)"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_getStack) (ws_consNe hd))) @ mEqTr
				(ws_ifT (mpbir (ws_leCong (pAddEq (ws_fstEq ws_getMem) (ws_stkV0One hd hk)) mEqId) h))
				(ws_runEq ws_getRestR
					(mEqTr (seq_consCongX (ws_fstEq ws_getMem)) (seq_consCong (ws_stkPop1 hk))) ws_getVars
					ws_getLabels ws_getFrames ws_getUsed (ws_grownEq ws_getMem (ws_stkV0One hd hk)))))
		(theorem F pub ws_ruleGrowFail
			((M O I R D K V L F U Mem N class) (hd #"ws_isSet D") (hk #"seq_of K N seq_univ")
				(h #"~ ws_le (pAdd (ws_mPages Mem) D) (ws_maxPages M)"))
			#"ws_cGrow M (ws_run (ws_cons (ws_inst O I) R) (seq_cons D K) V L F U Mem) = ws_run R (seq_cons ws_m32 K) V L F U Mem"
			'(mEqTr (ws_ifF (mtbir (Teqeq1 ws_getStack) (ws_consNe hd))) @ mEqTr
				(ws_ifF (mtbir (ws_leCong (pAddEq (ws_fstEq ws_getMem) (ws_stkV0One hd hk)) mEqId) h))
				(ws_ruleUn hk mEqId)))))
