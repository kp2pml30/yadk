# Transpiled once from R2.2-zf.2a/grow/trace.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended grow trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended grow program) F) model/wasm/extended/grow/program:)
		(prefix (only (model wasm extended grow tests) F) model/wasm/extended/grow/tests:)
		(only (model wasm core cong) ws-cc ws-cw ws-unfold))
	(export F ws-gcNat ws-gcSeq ws-gcSet ws-gcPath)
	(begin
		(define F (unit "model/wasm/extended/grow/trace"))
		(import-unit F model/wasm/extended/grow/program:F)
		(import-unit F model/wasm/extended/grow/tests:F)
		# Budgets 4 and 5, edge count 12, the stacks `[1]`, `[1, 1]`, `[2^32 - 1, 1]` and the results `[0, 2^32 - 1, 1]` (top first)
		(def F ws_gcN3 () class #"ms (ms (ms mz))")
		(def F ws_gcN4 () class #"ms ws_gcN3")
		(def F ws_gcN5 () class #"ms ws_gcN4")
		(def F ws_gcN12 () class #"ms (ms (ms (ms (ms (ms (ms ws_gcN5))))))")
		(def F ws_gcOne () class #"seq_cons (ms mz) bytes_empty")
		(def F ws_gcOnes () class #"seq_cons (ms mz) ws_gcOne")
		(def F ws_gcFail () class #"seq_cons ws_m32 ws_gcOne")
		(def F ws_gcWords () class #"seq_cons mz ws_gcFail")
		# The boot memory (one zero page) and the memory after the first `memory.grow`
		(def F ws_gcOct () class #"ws_image bytes_empty (ws_memSize ws_gcMod)")
		(def F ws_gcMem () class #"ws_memory (ms mz) ws_gcOct")
		(def F ws_gcGrown () class #"ws_grown ws_gcMem (ms mz)")
		# Every configuration of the run; the frame expects 3 results, the `if` label has kind block and arity 3
		(def F ws_gcStart () class
			#"ws_run (ws_cons (ws_inst ws_tCall mz) mz) bytes_empty bytes_empty mz mz mz ws_gcMem")
		(def F ws_gcFrame () class #"ws_cons (ws_frame ws_gcN3 mz bytes_empty bytes_empty mz mz) mz")
		(def F ws_gcLabel () class #"ws_cons (ws_label mz ws_gcN3 ws_gcThen bytes_empty mz) mz")
		(def F ws_gc1 () class #"ws_run ws_gcBody bytes_empty bytes_empty mz ws_gcFrame ws_gcN5 ws_gcMem")
		(def F ws_gc2 () class #"ws_run ws_gcCond ws_gcOne bytes_empty mz ws_gcFrame ws_gcN5 ws_gcMem")
		(def F ws_gc3 () class
			#"ws_run ws_gcThen bytes_empty bytes_empty ws_gcLabel ws_gcFrame ws_gcN5 ws_gcMem")
		(def F ws_gc4 () class
			#"ws_run ws_gcFirst ws_gcOne bytes_empty ws_gcLabel ws_gcFrame ws_gcN5 ws_gcMem")
		(def F ws_gc5 () class
			#"ws_run ws_gcMore ws_gcOne bytes_empty ws_gcLabel ws_gcFrame ws_gcN5 ws_gcGrown")
		(def F ws_gc6 () class
			#"ws_run ws_gcSecond ws_gcOnes bytes_empty ws_gcLabel ws_gcFrame ws_gcN5 ws_gcGrown")
		(def F ws_gc7 () class
			#"ws_run ws_gcRead ws_gcFail bytes_empty ws_gcLabel ws_gcFrame ws_gcN5 ws_gcGrown")
		(def F ws_gc8 () class
			#"ws_run ws_gcLoad (seq_cons u10000 ws_gcFail) bytes_empty ws_gcLabel ws_gcFrame ws_gcN5 ws_gcGrown")
		(def F ws_gc9 () class #"ws_run mz ws_gcWords bytes_empty ws_gcLabel ws_gcFrame ws_gcN5 ws_gcGrown")
		(def F ws_gc10 () class #"ws_run mz ws_gcWords bytes_empty mz ws_gcFrame ws_gcN5 ws_gcGrown")
		(def F ws_gc11 () class #"ws_run mz ws_gcWords bytes_empty mz mz mz ws_gcGrown")
		(define (ws-gcNat e)
			(mm1-lazy
				(let ((%m3 e))
					(cond ((and (pair? %m3) (equal? (car %m3) 'mz) (null? (cdr %m3))) (tac-return 'pZeroNat))
						((and (pair? %m3) (equal? (car %m3) 'ms) (pair? (cdr %m3)) (null? (cdr (cdr %m3))))
							(let* ((a (car (cdr %m3))))
								(tac-bind (ws-gcNat a) (lambda (%v5) (tac-return (list 'pSuccNat %v5))))))
						((and (pair? %m3) (equal? (car %m3) 'u10000) (null? (cdr %m3))) (tac-return 'tu10000))
						((and (pair? %m3) (equal? (car %m3) 'ws_m32) (null? (cdr %m3)))
							(tac-return 'ws_m32Nat))
						(#true (tac-bind (ws-unfold e) (lambda (%v6) (ws-gcNat %v6))))
						(else (mm1-error "match: no arm matches" %m3))))))
		(define-values (ws-gcSeq ws-gcSet)
			(letrec
				((ws-gcSeq
						(lambda (e)
							(mm1-lazy
								(let ((%m11 e)) (cond ((and (pair? %m11) (equal? (car %m11) 'bytes_empty) (null? (cdr %m11))) (tac-return '(seq_emptySeq))) ((and (pair? %m11) (equal? (car %m11) 'seq_cons) (pair? (cdr %m11)) (pair? (cdr (cdr %m11))) (null? (cdr (cdr (cdr %m11))))) (let* ((x (car (cdr %m11))) (s (car (cdr (cdr %m11))))) (tac-bind (tac-bind (ws-gcSet x) (lambda (%v13) (tac-return (list 'ws_univ %v13)))) (lambda (%v14) (tac-bind (ws-gcSeq s) (lambda (%v15) (tac-return (list 'ws_consSeq %v14 %v15)))))))) (#true (tac-bind (ws-unfold e) (lambda (%v16) (ws-gcSeq %v16)))) (else (mm1-error "match: no arm matches" %m11)))))))
					(ws-gcSet
						(lambda (e)
							(mm1-lazy
								(let ((%m22 e)) (cond ((and (pair? %m22) (equal? (car %m22) 'mz) (null? (cdr %m22))) (tac-return '(ws_natSet pZeroNat))) ((and (pair? %m22) (equal? (car %m22) 'bytes_empty) (null? (cdr %m22))) (tac-return '(ws_natSet pZeroNat))) ((and (pair? %m22) (equal? (car %m22) 'ms) (pair? (cdr %m22)) (null? (cdr (cdr %m22)))) (tac-bind (ws-gcNat e) (lambda (%v24) (tac-return (list 'ws_natSet %v24))))) ((and (pair? %m22) (equal? (car %m22) 'u10000) (null? (cdr %m22))) (tac-return '(ws_natSet tu10000))) ((and (pair? %m22) (equal? (car %m22) 'ws_m32) (null? (cdr %m22))) (tac-return '(ws_natSet ws_m32Nat))) ((and (pair? %m22) (equal? (car %m22) 'ws_pr) (pair? (cdr %m22)) (pair? (cdr (cdr %m22))) (null? (cdr (cdr (cdr %m22))))) (let* ((a (car (cdr %m22))) (b (car (cdr (cdr %m22))))) (tac-bind (ws-gcSet a) (lambda (%v25) (tac-bind (ws-gcSet b) (lambda (%v26) (tac-return (list 'ws_prSet %v25 %v26)))))))) ((and (pair? %m22) (equal? (car %m22) 'seq_cons) (pair? (cdr %m22)) (pair? (cdr (cdr %m22))) (null? (cdr (cdr (cdr %m22))))) (tac-bind (ws-gcSeq e) (lambda (%v27) (tac-return (list 'ws_seqSet %v27))))) ((and (pair? %m22) (equal? (car %m22) 'ws_gcMem) (null? (cdr %m22))) (tac-return 'ws_gcMemSet)) ((and (pair? %m22) (equal? (car %m22) 'ws_gcGrown) (null? (cdr %m22))) (tac-return 'ws_gcGrownSet)) (#true (tac-bind (ws-unfold e) (lambda (%v28) (ws-gcSet %v28)))) (else (mm1-error "match: no arm matches" %m22))))))))
				(values ws-gcSeq ws-gcSet)))
		(define (ws-gcPath acc es ts)
			(mm1-lazy
				(if (null? es) (tac-return acc)
					(tac-bind
						(tac-bind (ws-gcSet (car ts))
							(lambda (%v31)
								(tac-return (list 'ws_stepsNext acc (list 'ws_runEdge (car es)) %v31))))
						(lambda (%v32) (ws-gcPath %v32 (cdr es) (cdr ts)))))))
		(theorem F ws_gcN3Nat () #"pNat ws_gcN3"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-gcNat '(ws_gcN3)) (lambda (%v33) (mm1-refine %v33)))
						mm1-refine-value))))
		(theorem F ws_gcN5Nat () #"pNat ws_gcN5"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-gcNat '(ws_gcN5)) (lambda (%v34) (mm1-refine %v34)))
						mm1-refine-value))))
		(theorem F ws_gcRsSeq () #"seq_of ws_gcRs ws_gcN3 seq_univ"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-gcSeq '(ws_gcRs)) (lambda (%v35) (mm1-refine %v35)))
						mm1-refine-value))))
		(theorem F ws_gcOneSeq () #"seq_of ws_gcOne (ms mz) seq_univ"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-gcSeq '(ws_gcOne)) (lambda (%v36) (mm1-refine %v36)))
						mm1-refine-value))))
		(theorem F ws_gcFailSeq () #"seq_of ws_gcFail (ms (ms mz)) seq_univ"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-gcSeq '(ws_gcFail)) (lambda (%v37) (mm1-refine %v37)))
						mm1-refine-value))))
		(theorem F ws_gcWordsSeq () #"seq_of ws_gcWords ws_gcN3 seq_univ"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-gcSeq '(ws_gcWords)) (lambda (%v38) (mm1-refine %v38)))
						mm1-refine-value))))
		(theorem F ws_gcFuncSet () #"ws_isSet ws_gcFunc"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-gcSet '(ws_gcFunc)) (lambda (%v39) (mm1-refine %v39)))
						mm1-refine-value))))
		(theorem F pub ws_gcSize () #"ws_memSize ws_gcMod = u10000"
			'(mEqTr (pMulEq ws_getPages mEqId) (Tmul11 tu10000)))
		(theorem F pub ws_gcOctEq () #"ws_gcOct = seq_rep mz u10000"
			'(mEqTr
				(ws_appEq mEqId
					(ws_repEq
						(mEqTr (ws_minusEqN ws_lenEmpty)
							(ws_minusOf pZeroNat tu10000 (mEqTr (Tadd01 tu10000) (Teqcom ws_gcSize))))))
				(ws_appEmptyL (ws_repSeqZ tu10000))))
		(theorem F ws_gcOctSeq () #"seq_of (ws_mBytes ws_gcMem) u10000 seq_univ"
			'(mpbir (seq_ofCong (mEqTr ws_getMBytes ws_gcOctEq)) (ws_repSeqZ tu10000)))
		(theorem F ws_gcMemSet () #"ws_isSet ws_gcMem"
			'(ws_prSet (ws_natSet ws_grN1) (mpbir (ws_isSetCong ws_gcOctEq) (ws_seqSet (ws_repSeqZ tu10000)))))
		(theorem F ws_gcGrownSet () #"ws_isSet ws_gcGrown"
			'(ws_prSet
				(ws_natSet (mpbir (bNatCong (mEqTr (pAddEq ws_getMPages mEqId) ws_grOnePlusOne)) ws_grN2))
				(ws_seqSet (ws_appSeq ws_gcOctSeq (ws_repSeqZ (pMulNat ws_grN1 tu10000))))))
		# The final memory is the boot memory grown by one page: two pages, the boot octets then a zero page
		(theorem F pub ws_gcGrownTwo () #"ws_gcGrown = ws_grTwo ws_gcOct"
			'ws_grOne)
		(theorem F pub ws_gcGrownPages () #"ws_mPages ws_gcGrown = ms (ms mz)"
			'(mEqTr ws_grownPages (mEqTr (pAddEq ws_getMPages mEqId) ws_grOnePlusOne)))
		# Cost `0 + 0 + 3 + 2 = 5`
		(theorem F pub ws_gcCost () #"ws_cost ws_gcFunc = ws_gcN5"
			'(mEqTr ws_costFunc @ mEqTr
				(pAddEq
					(mEqTr (pAddEq (mEqTr (pAddEq ws_lenEmpty ws_lenEmpty) (pAdd0 pZeroNat)) mEqId)
						(Tadd01 ws_gcN3Nat)) mEqId) @ mEqTr (pAddS ws_gcN3Nat ws_grN1) @ Tsuceq @ mEqTr
				(pAddS ws_gcN3Nat pZeroNat) (Tsuceq (pAdd0 ws_gcN3Nat))))
		(theorem F ws_gcUsed () #"pAdd mz (ws_cost ws_gcFunc) = ws_gcN5"
			'(mEqTr (pAddEq mEqId ws_gcCost) (Tadd01 ws_gcN5Nat)))
		(theorem F pub ws_gcModF () #"ws_at (ws_funcs ws_gcMod) mz = ws_gcFunc"
			'(mEqTr (ws_atEq ws_getFuncs mEqId) (ws_atCons0 ws_gcFuncSet (! seq_emptySeq seq_univ))))
		(theorem F ws_gcRevZero ((S class)) #"seq_rev S mz = bytes_empty"
			(with-dummies (aux1 aux2 aux3) 'ws_relZero))
		(theorem F ws_gcRevEmpty () #"ws_rev bytes_empty = bytes_empty"
			'(mEqTr (ws_revEqN mEqId ws_lenEmpty) ws_gcRevZero))
		(theorem F ws_gcTakeEmpty () #"seq_take bytes_empty (ws_len bytes_empty) = bytes_empty"
			'(mEqTr (ws_takeEq mEqId ws_lenEmpty) ws_takeZero))
		(theorem F ws_gcDropEmpty () #"seq_drop bytes_empty (ws_len bytes_empty) = bytes_empty"
			'(mEqTr (ws_dropEq mEqId ws_lenEmpty) (ws_dropAll (! seq_emptySeq seq_univ))))
		# The 12 `ws_next` edges; the call admits iff `5 <= B`
		(theorem F ws_gcE1 ((B class) (hb #"ws_le ws_gcN5 B")) #"ws_next ws_gcMod B ws_gcStart = ws_gc1"
			'(mEqTr (ws_doCall ws_runLive ws_getCode) @ mEqTr
				(ws_ruleCall ws_gcModF (ws_leZero (! seq_emptySeq seq_univ))
					(mpbir (ws_leCong ws_gcUsed mEqId) hb)) @ ws_runEq mEqId mEqId
				(mEqTr
					(ws_appEq (mEqTr (ws_revEq ws_gcTakeEmpty) ws_gcRevEmpty)
						(mEqTr (ws_repEq ws_lenEmpty) ws_repZero)) (ws_appEmptyR (! seq_emptySeq seq_univ)))
				mEqId
				(ws_prEq (ws_frameEq (ws_lenOf ws_gcRsSeq) mEqId ws_gcDropEmpty mEqId mEqId mEqId) mEqId)
				ws_gcUsed mEqId))
		(theorem F ws_gcE1Trap ((B class) (hb #"~ ws_le ws_gcN5 B"))
			#"ws_next ws_gcMod B ws_gcStart = ws_budget ws_gcMem"
			'(mEqTr (ws_doCall ws_runLive ws_getCode)
				(ws_ruleCallBudget ws_gcModF (ws_leZero (! seq_emptySeq seq_univ))
					(mtbir (ws_leCong ws_gcUsed mEqId) hb))))
		(theorem F ws_gcE2 ((B class)) #"ws_next ws_gcMod B ws_gc1 = ws_gc2"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		(theorem F ws_gcE3 ((B class)) #"ws_next ws_gcMod B ws_gc2 = ws_gc3"
			'(mEqTr (ws_doIf ws_runLive ws_getCode) @ mEqTr
				(ws_ruleIfThen (ws_natSet ws_grN1) (pPeano1 pZeroNat) (! seq_emptySeq seq_univ)
					(ws_leZero (! seq_emptySeq seq_univ))) @ ws_runEq mEqId ws_gcTakeEmpty mEqId
				(ws_prEq (ws_labelEq mEqId (ws_lenOf ws_gcRsSeq) mEqId ws_gcDropEmpty mEqId) mEqId) mEqId
				mEqId mEqId))
		(theorem F ws_gcE4 ((B class)) #"ws_next ws_gcMod B ws_gc3 = ws_gc4"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		# First `memory.grow 1`: `1 + 1 <= 2`, pushes the old count 1
		(theorem F ws_gcE5 ((B class)) #"ws_next ws_gcMod B ws_gc4 = ws_gc5"
			'(mEqTr (ws_doGrow ws_runLive ws_getCode) @ mEqTr
				(ws_ruleGrowOk (ws_natSet ws_grN1) (! seq_emptySeq seq_univ)
					(mpbir (ws_leCong (mEqTr (pAddEq ws_getMPages mEqId) ws_grOnePlusOne) ws_getMax)
						(ordLtSuccSelf ws_grN2))) @ ws_runEq mEqId (seq_consCongX ws_getMPages) mEqId mEqId
				mEqId mEqId mEqId))
		(theorem F ws_gcE6 ((B class)) #"ws_next ws_gcMod B ws_gc5 = ws_gc6"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		# Second `memory.grow 1`: `2 + 1 > 2`, pushes `2^32 - 1`, memory unchanged
		(theorem F ws_gcE7 ((B class)) #"ws_next ws_gcMod B ws_gc6 = ws_gc7"
			'(mEqTr (ws_doGrow ws_runLive ws_getCode)
				(ws_ruleGrowFail (ws_natSet ws_grN1) ws_gcOneSeq
					(mtbir (ws_leCong (mEqTr (pAddEq ws_gcGrownPages mEqId) ws_grTwoPlusOne) ws_getMax)
						(ordIrrefl ws_gcN3Nat)))))
		(theorem F ws_gcE8 ((B class)) #"ws_next ws_gcMod B ws_gc7 = ws_gc8"
			'(mEqTr (ws_doC32 ws_runLive ws_getCode) ws_ruleConst))
		# `i32.load8_u` at 65536 reads the first octet of the new page
		(theorem F ws_gcE9 ((B class)) #"ws_next ws_gcMod B ws_gc8 = ws_gc9"
			'(mEqTr (ws_doLoad ws_runLive ws_getCode) @ mEqTr
				(ws_ruleLoadHit (ws_natSet tu10000) ws_gcFailSeq
					(mpbir (ws_inEq ws_gcGrownPages ws_grEaPage) ws_grPageLtTwo)) @ ws_runEq mEqId
				(seq_consCongX @ mEqTr (ws_atEq mEqId ws_grEaPage) @ ws_grownNew ws_gcOctSeq ws_grN1 pZeroNat
					(pAdd0 tu10000) (mpbir (ordLtCongR (Tmul11 tu10000)) ws_zeroLtPage)) mEqId mEqId mEqId
				mEqId mEqId))
		(theorem F ws_gcE10 ((B class)) #"ws_next ws_gcMod B ws_gc9 = ws_gc10"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) @ mEqTr (ws_ruleEndBlock (ws_lenOf ws_gcWordsSeq)) @
				ws_runEq mEqId (ws_appEmptyR ws_gcWordsSeq) mEqId mEqId mEqId mEqId mEqId))
		(theorem F ws_gcE11 ((B class)) #"ws_next ws_gcMod B ws_gc10 = ws_gc11"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) @ mEqTr (ws_ruleEndFrame (ws_lenOf ws_gcWordsSeq)) @
				mEqTr
				(ws_ruleReturnFrame
					(mpbir (ws_leCong mEqId (ws_lenOf ws_gcWordsSeq)) (ordLtSuccSelf ws_gcN3Nat))) @ ws_runEq
				mEqId (mEqTr (ws_appEq (ws_takeAll ws_gcWordsSeq) mEqId) (ws_appEmptyR ws_gcWordsSeq)) mEqId
				mEqId mEqId mEqId mEqId))
		(theorem F ws_gcE12 ((B class)) #"ws_next ws_gcMod B ws_gc11 = ws_ok ws_gcWords ws_gcGrown"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot))
		# 4.4: the empty data fits and invocation of export 0 with no arguments is the start state
		(theorem F ws_gcImageEq ((D E Z class)) #"D = E -> ws_image D Z = ws_image E Z"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cc '(ws_image D Z) 'D))))
		(theorem F pub ws_gcFits () #"ws_fits ws_gcMod"
			'(mpbir (ws_leCong (mEqTr (ws_lenEq ws_getData) ws_lenEmpty) ws_gcSize)
				(ordNonzero (pSuccNat tu10000) (pPeano1 tu10000))))
		(theorem F pub ws_gcBoot () #"ws_boot ws_gcMod bytes_empty = ws_gcStart"
			'(mEqTr (ws_bootAccept ws_gcFits)
				(ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId
					(ws_memoryEq ws_getPages (ws_gcImageEq ws_getData)))))
		(theorem F ws_gcStepsCongS ((M B K S S2 T class))
			#"S = S2 -> (ws_steps M B K S T <-> ws_steps M B K S2 T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(ws_steps M B K S T) 'S))))
		(theorem F ws_gcN5le5 () #"ws_le ws_gcN5 ws_gcN5"
			'(ordLtSuccSelf ws_gcN5Nat))
		(theorem F ws_gcN5nle4 () #"~ ws_le ws_gcN5 ws_gcN4"
			'(ordIrrefl ws_gcN5Nat))
		# Budget 5: 12 live edges from boot to success with results `[0, 2^32 - 1, 1]` and the two-page memory
		(theorem F pub ws_gcRun ()
			#"ws_steps ws_gcMod ws_gcN5 ws_gcN12 (ws_boot ws_gcMod bytes_empty) (ws_ok ws_gcWords ws_gcGrown)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (ws-gcSet '(ws_gcStart)) (lambda (%v42) (tac-return (list 'ws_stepsRefl %v42)))) (lambda (%v43) (ws-gcPath %v43 '((ws_gcE1 ws_gcN5le5) ws_gcE2 ws_gcE3 ws_gcE4 ws_gcE5 ws_gcE6 ws_gcE7 ws_gcE8 ws_gcE9 ws_gcE10 ws_gcE11 ws_gcE12) '((ws_gc1) (ws_gc2) (ws_gc3) (ws_gc4) (ws_gc5) (ws_gc6) (ws_gc7) (ws_gc8) (ws_gc9) (ws_gc10) (ws_gc11) (ws_ok (ws_gcWords) (ws_gcGrown))))))
								(lambda (%v44) (tac-return (list 'mpbir '(ws_gcStepsCongS ws_gcBoot) %v44))))
							(lambda (%v45) (mm1-refine %v45))) mm1-refine-value))))
		# Budget 4: the entry call traps, one edge
		(theorem F pub ws_gcLow ()
			#"ws_steps ws_gcMod ws_gcN4 (ms mz) (ws_boot ws_gcMod bytes_empty) (ws_budget ws_gcMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (ws-gcSet '(ws_gcStart)) (lambda (%v46) (tac-return (list 'ws_stepsRefl %v46)))) (lambda (%v47) (ws-gcPath %v47 '((ws_gcE1Trap ws_gcN5nle4)) '((ws_budget (ws_gcMem))))))
								(lambda (%v48) (tac-return (list 'mpbir '(ws_gcStepsCongS ws_gcBoot) %v48))))
							(lambda (%v49) (mm1-refine %v49))) mm1-refine-value))))
		(theorem F pub ws_gcReach ()
			#"ws_reach ws_gcMod ws_gcN5 (ws_boot ws_gcMod bytes_empty) (ws_ok ws_gcWords ws_gcGrown)"
			'(ws_stepsReach ws_gcRun))))
