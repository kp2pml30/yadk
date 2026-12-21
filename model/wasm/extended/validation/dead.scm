# Transpiled once from R2.2-zf.2a/validation/dead.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended validation dead)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended example trace) F) model/wasm/extended/example/trace:)
		(prefix (only (model wasm extended validation example) F) model/wasm/extended/validation/example:)
		(only (model wasm core cong) ws-unfold)
		(only (model wasm extended example states) ws-natp ws-seqp)
		(only (model wasm extended validation example) ws-xlt ws-xname ws-xnk ws-xnth ws-xseq ws-xset))
	(export F ws-doks ws-dcases ws-dsetp ws-dpath)
	(begin
		(define F (unit "model/wasm/extended/validation/dead"))
		(import-unit F model/wasm/extended/example/trace:F)
		(import-unit F model/wasm/extended/validation/example:F)
		# R2.2-slice2 `pdM`: `return; i64.add; i64.add; return`, no parameters, results or locals, peak 0, one page of
		# at most one. The second `i64.add` pops one known `i64` and one missing slot
		(def F ws_dRet () class #"ws_cons (ws_inst ws_tRet mz) mz")
		(def F ws_dAdd2 () class #"ws_cons (ws_inst ws_tA64 mz) ws_dRet")
		(def F ws_dAdd1 () class #"ws_cons (ws_inst ws_tA64 mz) ws_dAdd2")
		(def F ws_dBody () class #"ws_cons (ws_inst ws_tRet mz) ws_dAdd1")
		(def F ws_dFunc () class #"ws_func bytes_empty bytes_empty bytes_empty ws_dBody mz")
		(def F ws_dMod () class #"ws_module (seq_cons ws_dFunc bytes_empty) (ms mz) (ms mz) bytes_empty")
		# Typing certificate: rows in premise order under the function label `[]`
		(def F ws_dFs () class #"seq_cons ws_dFunc bytes_empty")
		(def F ws_dG () class #"seq_cons bytes_empty bytes_empty")
		(def F ws_dI64 () class #"seq_cons (ms mz) bytes_empty")
		(def F ws_dI64x2 () class #"seq_cons (ms mz) ws_dI64")
		(def F ws_dE () class
			#"ws_pr (ws_jdg ws_dG mz (ms mz) bytes_empty bytes_empty mz) (ws_aux mz mz mz bytes_empty mz mz mz mz mz mz)")
		(def F ws_dR1 () class
			#"ws_pr (ws_jdg ws_dG ws_dRet (ms mz) ws_dI64 bytes_empty mz) (ws_aux ws_tRet mz mz ws_dI64 mz mz mz mz mz mz)")
		(def F ws_dR2 () class
			#"ws_pr (ws_jdg ws_dG ws_dAdd2 (ms mz) ws_dI64 bytes_empty mz) (ws_aux ws_tA64 mz ws_dRet bytes_empty ws_dI64x2 ws_dI64 mz mz mz mz)")
		(def F ws_dR3 () class
			#"ws_pr (ws_jdg ws_dG ws_dAdd1 (ms mz) bytes_empty bytes_empty mz) (ws_aux ws_tA64 mz ws_dAdd2 bytes_empty ws_dI64x2 ws_dI64 mz mz mz mz)")
		(def F ws_dR4 () class
			#"ws_pr (ws_jdg ws_dG ws_dBody mz bytes_empty bytes_empty mz) (ws_aux ws_tRet mz ws_dAdd1 bytes_empty mz mz mz mz mz mz)")
		(def F ws_dD () class
			#"seq_cons ws_dE (seq_cons ws_dR1 (seq_cons ws_dR2 (seq_cons ws_dR3 (seq_cons ws_dR4 bytes_empty))))")
		(define ws-doks '(ws_dOk0 ws_dOk1 ws_dOk2 ws_dOk3 ws_dOk4))
		(define (ws-dcases k)
			(if (< k 0) '(La1i (absurd bytes_noZeroIndex))
				(list 'ws_caseStep (ws-xnk k)
					(list 'ws_rowOkAt 'ws_dSeqD (ws-xname "ws_dNth" k) (mm1-nth k ws-doks))
					(ws-dcases (- k 1)))))
		(theorem F ws_dSetF () #"ws_isSet ws_dFunc"
			(mm1-proof (ws-xset 'ws_dFunc)))
		(theorem F ws_dSeqI () #"seq_of ws_dI64 (ms mz) ws_types"
			'(ws_consSeq ws_tyI64 (! seq_emptySeq ws_types)))
		(theorem F ws_dSeqII () #"seq_of ws_dI64x2 (ms (ms mz)) ws_types"
			'(ws_consSeq ws_tyI64 ws_dSeqI))
		(theorem F ws_dTys1 () #"ws_tys ws_dI64"
			'(!! ws_seqEx aux1 ws_dSeqI))
		(theorem F ws_dAppI () #"ws_dI64 = ws_app ws_dI64 bytes_empty"
			'(Teqcom @ ws_appEmptyR ws_dSeqI))
		# Peaks: dead code adds nothing, the live `return` sees an empty stack
		(theorem F ws_dPkD ((N class)) #"mz = ws_max (ws_height (ms mz) N) mz"
			'(Teqcom @ mEqTr (ws_maxEq ws_heightDead mEqId) (ws_maxSame pZeroNat)))
		(theorem F ws_dPkL () #"mz = ws_max (ws_height mz (ws_len bytes_empty)) mz"
			'(Teqcom @ mEqTr (ws_maxEq (mEqTr ws_heightLive ws_lenEmpty) mEqId) (ws_maxSame pZeroNat)))
		(theorem F ws_dSeqD () #"seq_of ws_dD (ms (ms (ms (ms (ms mz))))) seq_univ"
			(mm1-proof (ws-xseq 'ws_dD)))
		(theorem F ws_dNth0 () #"ws_nth ws_dD mz ws_dE"
			(mm1-proof (ws-xnth 'ws_dD 0)))
		(theorem F ws_dNth1 () #"ws_nth ws_dD (ms mz) ws_dR1"
			(mm1-proof (ws-xnth 'ws_dD 1)))
		(theorem F ws_dNth2 () #"ws_nth ws_dD (ms (ms mz)) ws_dR2"
			(mm1-proof (ws-xnth 'ws_dD 2)))
		(theorem F ws_dNth3 () #"ws_nth ws_dD (ms (ms (ms mz))) ws_dR3"
			(mm1-proof (ws-xnth 'ws_dD 3)))
		(theorem F ws_dNth4 () #"ws_nth ws_dD (ms (ms (ms (ms mz)))) ws_dR4"
			(mm1-proof (ws-xnth 'ws_dD 4)))
		# Dead end of the body
		(theorem F ws_dOk0 () #"ws_rowOk ws_dFs bytes_empty bytes_empty ws_dD mz ws_dE"
			'(ws_rowOkI @ ws_ruleEndI ws_xTys0 ws_xTys0 ws_xTys0 (ws_popdAll ws_xSeqE) ws_xPkD))
		# Dead final `return`: no results to pop, the known `i64` is kept
		(theorem F ws_dOk1 () #"ws_rowOk ws_dFs bytes_empty bytes_empty ws_dD (ms mz) ws_dR1"
			`(ws_rowOkI @ ws_ruleRetI ws_dTys1 ws_xTys0 ws_dTys1 (ws_popdNone ws_dSeqI)
				(ws_beforeI ws_dNth0 ,(ws-xlt 0 1) ws_fstPr) ws_dPkD))
		# Second `i64.add`: one known `i64` and one missing slot (dead prefix pop)
		(theorem F ws_dOk2 () #"ws_rowOk ws_dFs bytes_empty bytes_empty ws_dD (ms (ms mz)) ws_dR2"
			`(ws_rowOkI @ ws_ruleSimpleI ws_dTys1 ws_xTys0 ws_xTys0 ws_effA64I
				(ws_popdDead (Teqcom @ ws_appSingle (ws_natSet (pSuccNat pZeroNat))) (ws_seqSet ws_dSeqI))
				(ws_beforeI ws_dNth1 ,(ws-xlt 1 2)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId ws_dAppI mEqId mEqId))) ws_dPkD))
		# First `i64.add`: both operands missing
		(theorem F ws_dOk3 () #"ws_rowOk ws_dFs bytes_empty bytes_empty ws_dD (ms (ms (ms mz))) ws_dR3"
			`(ws_rowOkI @ ws_ruleSimpleI ws_xTys0 ws_xTys0 ws_xTys0 ws_effA64I
				(ws_popdDead (Teqcom @ ws_appEmptyL ws_dSeqII) (ws_seqSet ws_dSeqII))
				(ws_beforeI ws_dNth2 ,(ws-xlt 2 3)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId ws_dAppI mEqId mEqId))) ws_dPkD))
		# Live `return` of no results; the rest is dead
		(theorem F ws_dOk4 () #"ws_rowOk ws_dFs bytes_empty bytes_empty ws_dD (ms (ms (ms (ms mz)))) ws_dR4"
			`(ws_rowOkI @ ws_ruleRetI ws_xTys0 ws_xTys0 ws_xTys0 (ws_popdAll ws_xSeqE)
				(ws_beforeI ws_dNth3 ,(ws-xlt 3 4) ws_fstPr) ws_dPkL))
		(theorem F ws_dRows ((i r set))
			#"bytes_at ws_dD i r -> ws_rowOk ws_dFs bytes_empty bytes_empty ws_dD i r"
			`(Lmpd (Lsyl anl (seq_bound ws_dSeqD)) ,(ws-dcases 4)))
		(theorem F ws_dCert () #"ws_cert ws_dFs bytes_empty bytes_empty ws_dD"
			'(ian (!! ws_seqEx aux1 ws_dSeqD) (!! ax_gen i @ !! ax_gen r ws_dRows)))
		(theorem F ws_dTyped () #"ws_typed ws_dFs bytes_empty bytes_empty bytes_empty ws_dBody mz"
			'(ws_typedI ws_xTys0 ws_xTys0 ws_xTys0 ws_xAppE ws_revEmpty ws_dSeqD ws_dCert ws_dNth4 ws_fstPr))
		(theorem F pub ws_dValid () #"ws_valid ws_dMod"
			'(ws_validOne ws_dSetF (ordLtSuccSelf (pSuccNat pZeroNat)) ws_xLe bytes_emptySeq
				(ws_funcOkI ws_dTyped)))
		# Execution of export 0 with no arguments: the call, the live `return`, the root end
		(def F ws_dOct () class #"ws_image bytes_empty (ws_memSize ws_dMod)")
		(def F ws_dMem () class #"ws_memory (ms mz) ws_dOct")
		(def F ws_dStart () class
			#"ws_run (ws_cons (ws_inst ws_tCall mz) mz) bytes_empty bytes_empty mz mz mz ws_dMem")
		(def F ws_dFrame () class #"ws_cons (ws_frame mz mz bytes_empty bytes_empty mz mz) mz")
		(def F ws_d1 () class #"ws_run ws_dBody bytes_empty bytes_empty mz ws_dFrame (ms (ms mz)) ws_dMem")
		(def F ws_d2 () class #"ws_run mz bytes_empty bytes_empty mz mz mz ws_dMem")
		(theorem F ws_dSizeNat () #"pNat (ws_memSize ws_dMod)"
			'(pMulNat (mpbir (bNatCong ws_getPages) (pSuccNat pZeroNat)) tu10000))
		(theorem F ws_dOctEq () #"ws_dOct = seq_rep mz (ws_memSize ws_dMod)"
			'(mEqTr
				(ws_appEq mEqId
					(ws_repEq
						(mEqTr (ws_minusEqN ws_lenEmpty)
							(ws_minusOf pZeroNat ws_dSizeNat (Dadd01 (La1i ws_dSizeNat) tru)))))
				(ws_appEmptyL (ws_repSeqZ ws_dSizeNat))))
		(theorem F ws_dMemSet () #"ws_isSet ws_dMem"
			'(ws_prSet (ws_natSet (pSuccNat pZeroNat))
				(mpbir (ws_isSetCong ws_dOctEq) (ws_seqSet (ws_repSeqZ ws_dSizeNat)))))
		(define (ws-dsetp e)
			(mm1-lazy
				(let ((%m6 e))
					(cond
						((and (pair? %m6) (equal? (car %m6) 'mz) (null? (cdr %m6)))
							(tac-return '(ws_natSet pZeroNat)))
						((and (pair? %m6) (equal? (car %m6) 'bytes_empty) (null? (cdr %m6)))
							(tac-return '(ws_natSet pZeroNat)))
						((and (pair? %m6) (equal? (car %m6) 'ms) (pair? (cdr %m6)) (null? (cdr (cdr %m6))))
							(tac-bind (ws-natp e) (lambda (%v8) (tac-return (list 'ws_natSet %v8)))))
						((and (pair? %m6) (equal? (car %m6) 'ws_pr) (pair? (cdr %m6)) (pair? (cdr (cdr %m6)))
								(null? (cdr (cdr (cdr %m6)))))
							(let* ((a (car (cdr %m6))) (b (car (cdr (cdr %m6)))))
								(tac-bind (ws-dsetp a) (lambda (%v9) (tac-bind (ws-dsetp b) (lambda (%v10) (tac-return (list 'ws_prSet %v9 %v10))))))))
						((and (pair? %m6) (equal? (car %m6) 'seq_cons) (pair? (cdr %m6))
								(pair? (cdr (cdr %m6))) (null? (cdr (cdr (cdr %m6)))))
							(tac-bind (ws-seqp e) (lambda (%v11) (tac-return (list 'ws_seqSet %v11)))))
						((and (pair? %m6) (equal? (car %m6) 'ws_dMem) (null? (cdr %m6)))
							(tac-return 'ws_dMemSet))
						(#true (tac-bind (ws-unfold e) (lambda (%v12) (ws-dsetp %v12))))
						(else (mm1-error "match: no arm matches" %m6))))))
		(define (ws-dpath acc es ts)
			(mm1-lazy
				(if (null? es) (tac-return acc)
					(tac-bind
						(tac-bind (ws-dsetp (car ts))
							(lambda (%v15)
								(tac-return (list 'ws_stepsNext acc (list 'ws_runEdge (car es)) %v15))))
						(lambda (%v16) (ws-dpath %v16 (cdr es) (cdr ts)))))))
		(theorem F ws_dCost () #"ws_cost ws_dFunc = ms (ms mz)"
			'(mEqTr ws_costFunc @ mEqTr
				(pAddEq
					(mEqTr (pAddEq (mEqTr (pAddEq ws_lenEmpty ws_lenEmpty) (pAdd0 pZeroNat)) mEqId)
						(pAdd0 pZeroNat)) mEqId) (Tadd01 (pSuccNat (pSuccNat pZeroNat)))))
		(theorem F ws_dModF () #"ws_at (ws_funcs ws_dMod) mz = ws_dFunc"
			'(mEqTr (ws_atEq ws_getFuncs mEqId) (ws_atCons0 ws_dSetF ws_xSeqE)))
		# The call is admitted when the budget covers the frame's 2 slots
		(theorem F ws_dE1 ((B class) (hb #"ws_le (ms (ms mz)) B")) #"ws_next ws_dMod B ws_dStart = ws_d1"
			'(mEqTr (ws_doCall ws_runLive ws_getCode) @ mEqTr
				(ws_ruleCall ws_dModF (ws_leZero ws_xSeqE)
					(mpbir
						(ws_leCong (mEqTr (pAddEq mEqId ws_dCost) (Tadd01 (pSuccNat (pSuccNat pZeroNat))))
							mEqId) hb)) @ ws_runEq mEqId mEqId
				(mEqTr
					(ws_appEq (mEqTr (ws_revEq (mEqTr (ws_takeEq mEqId ws_lenEmpty) ws_takeZero)) ws_revEmpty)
						(mEqTr (ws_repEq ws_lenEmpty) ws_repZero)) ws_xAppE) mEqId
				(ws_prEq
					(ws_frameEq ws_lenEmpty mEqId (mEqTr (ws_dropEq mEqId ws_lenEmpty) (ws_dropAll ws_xSeqE))
						mEqId mEqId mEqId) mEqId)
				(mEqTr (pAddEq mEqId ws_dCost) (Tadd01 (pSuccNat (pSuccNat pZeroNat)))) mEqId))
		(theorem F ws_dE2 ((B class)) #"ws_next ws_dMod B ws_d1 = ws_d2"
			'(mEqTr (ws_doRet ws_runLive ws_getCode) @ mEqTr ws_ruleRetTop @ mEqTr
				(ws_ruleReturnFrame (mpbir (ws_leCong mEqId ws_lenEmpty) (ordLtSuccSelf pZeroNat))) @ ws_runEq
				mEqId (mEqTr (ws_appEq ws_takeZero mEqId) ws_xAppE) mEqId mEqId mEqId mEqId mEqId))
		(theorem F ws_dE3 ((B class)) #"ws_next ws_dMod B ws_d2 = ws_ok bytes_empty ws_dMem"
			'(mEqTr (ws_doEnd ws_runLive ws_getCode) ws_ruleEndRoot))
		(theorem F pub ws_dFits () #"ws_fits ws_dMod"
			'(mpbir (ws_leCong (mEqTr (ws_lenEq ws_getData) ws_lenEmpty) mEqId)
				(ordNonzero (pSuccNat ws_dSizeNat) (pPeano1 ws_dSizeNat))))
		(theorem F pub ws_dBoot () #"ws_boot ws_dMod bytes_empty = ws_dStart"
			'(mEqTr (ws_bootAccept ws_dFits)
				(ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId
					(ws_memoryEq ws_getPages (ws_imageEqD ws_getData)))))
		# Three live edges from instantiation to success with no results, for any budget of at least 2 slots
		(theorem F pub ws_dSteps ((B class) (hb #"ws_le (ms (ms mz)) B"))
			#"ws_steps ws_dMod B (ms (ms (ms mz))) (ws_boot ws_dMod bytes_empty) (ws_ok bytes_empty ws_dMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (ws-dsetp '(ws_dStart)) (lambda (%v17) (tac-return (list 'ws_stepsRefl %v17)))) (lambda (%v18) (ws-dpath %v18 '((ws_dE1 hb) ws_dE2 ws_dE3) '((ws_d1) (ws_d2) (ws_ok (bytes_empty) (ws_dMem))))))
								(lambda (%v19) (tac-return (list 'mpbir '(ws_stepsCongS ws_dBoot) %v19))))
							(lambda (%v20) (mm1-refine %v20))) mm1-refine-value))))
		(theorem F pub ws_dStepsExact ()
			#"ws_steps ws_dMod (ms (ms mz)) (ms (ms (ms mz))) (ws_boot ws_dMod bytes_empty) (ws_ok bytes_empty ws_dMem)"
			'(ws_dSteps (ordLtSuccSelf (pSuccNat (pSuccNat pZeroNat)))))))
