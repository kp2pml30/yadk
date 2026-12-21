# Transpiled once from R2.2-zf.2a/run/step.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended run step)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended control ctrl) F) model/wasm/extended/control/ctrl:)
		(only (model wasm core cong) ws-cc ws-cw))
	(export F ws-nat ws-ne ws-skip ws-do)
	(begin
		(define F (unit "model/wasm/extended/run/step"))
		(import-unit F model/wasm/extended/control/ctrl:F)
		# 4.3 Step/pure, Step/read, ctxt-instrs/label/frame: the explicit context focuses the current instruction
		(def F ws_exec ((M B S class)) class
			#"ws_if (ws_op S = ws_tC32) (ws_cConst S) (ws_if (ws_op S = ws_tC64) (ws_cConst S) ( ws_if (ws_op S = ws_tA32) (ws_cA32 S) (ws_if (ws_op S = ws_tA64) (ws_cA64 S) ( ws_if (ws_op S = ws_tS32) (ws_cS32 S) (ws_if (ws_op S = ws_tS64) (ws_cS64 S) ( ws_if (ws_op S = ws_tE32) (ws_cE32 S) (ws_if (ws_op S = ws_tE64) (ws_cE64 S) ( ws_if (ws_op S = ws_tZ32) (ws_cZ32 S) (ws_if (ws_op S = ws_tZ64) (ws_cZ64 S) ( ws_if (ws_op S = ws_tGet) (ws_cGet S) (ws_if (ws_op S = ws_tSet) (ws_cSet S) ( ws_if (ws_op S = ws_tBlock) (ws_cBlock S) (ws_if (ws_op S = ws_tLoop) (ws_cLoop S) ( ws_if (ws_op S = ws_tBr) (ws_cBr S) (ws_if (ws_op S = ws_tBrIf) (ws_cBrIf S) ( ws_if (ws_op S = ws_tCall) (ws_cCall M B S) (ws_if (ws_op S = ws_tRet) (ws_cRet S) ( ws_if (ws_op S = ws_tLoad) (ws_cLoad S) (ws_if (ws_op S = ws_tStore) (ws_cStore S) ( ws_if (ws_op S = ws_tSize) (ws_cSize S) (ws_if (ws_op S = ws_tIf) (ws_cIf S) ( ws_if (ws_op S = ws_tTail) (ws_cTail M B S) (ws_if (ws_op S = ws_tGrow) (ws_cGrow M S) ( ws_bad (ws_mem S)))))))))))))))))))))))))")
		(def F ws_work ((M B S class)) class #"ws_if (ws_code S = mz) (ws_cEnd S) (ws_exec M B S)")
		# The successor of `S` in module `M` under the fixed budget `B`; terminal states are fixed points
		(def F ws_next ((M B S class)) class #"ws_if (ws_live S) (ws_work M B S) S")
		# One genuine edge: a live source and its unique successor
		(def F ws_step ((M B S T class)) wff #"ws_live S /\ T = ws_next M B S")
		(define (ws-nat n) (if (= n 0) 'pZeroNat (list 'pSuccNat (ws-nat (- n 1)))))
		(define (ws-ne k j)
			(if (= j 0) (list 'pPeano1 (ws-nat (- k 1)))
				(list 'mtbir (list 'pPeano2 (ws-nat (- k 1)) (ws-nat (- j 1))) (ws-ne (- k 1) (- j 1)))))
		(define (ws-skip k j)
			(if (= j k) '(ws_ifT (ws_opOf h2))
				(list 'mEqTr (list 'ws_ifF (list 'mtbir '(Teqeq1 (ws_opOf h2)) (ws-ne k j)))
					(ws-skip k (+ j 1)))))
		(define (ws-do k)
			(list 'mEqTr '(ws_ifT h1) (list 'mEqTr '(ws_ifF (mtbir (Teqeq1 h2) ws_prNe)) (ws-skip k 0))))
		(theorem F pub ws_stepDet ((M B S T V class)) #"ws_step M B S T /\ ws_step M B S V -> T = V"
			'(sylc Teqtr4 (Lsyl anr anl) (Lsyl anr anr)))
		(theorem F pub ws_terminalNoStep ((M B S T class)) #"~ ws_live S -> ~ ws_step M B S T"
			'(con3 anl))
		(theorem F pub ws_runEdge ((M B C K V L F U Mem T class))
			#"ws_next M B (ws_run C K V L F U Mem) = T -> ws_step M B (ws_run C K V L F U Mem) T"
			'(iand (La1i ws_runLive) Teqcom))
		(theorem F pub ws_okNotLive ((K Mem class)) #"~ ws_live (ws_ok K Mem)"
			(mm1-proof
				(mm1-focus
					(tac-bind (mm1-refine (list 'mt 'anr (list 'mtbir '(Teqeq1 ws_fstPr) (ws-ne 1 0))))
						mm1-refine-value))))
		(theorem F pub ws_budgetNotLive ((Mem class)) #"~ ws_live (ws_budget Mem)"
			(mm1-proof
				(mm1-focus
					(tac-bind (mm1-refine (list 'mt 'anr (list 'mtbir '(Teqeq1 ws_fstPr) (ws-ne 2 0))))
						mm1-refine-value))))
		(theorem F pub ws_boundsNotLive ((Mem class)) #"~ ws_live (ws_bounds Mem)"
			(mm1-proof
				(mm1-focus
					(tac-bind (mm1-refine (list 'mt 'anr (list 'mtbir '(Teqeq1 ws_fstPr) (ws-ne 3 0))))
						mm1-refine-value))))
		(theorem F pub ws_badNotLive ((Mem class)) #"~ ws_live (ws_bad Mem)"
			(mm1-proof
				(mm1-focus
					(tac-bind (mm1-refine (list 'mt 'anr (list 'mtbir '(Teqeq1 ws_fstPr) (ws-ne 4 0))))
						mm1-refine-value))))
		(theorem F pub ws_outcomesDistinct ((K Mem V class)) #"~ ws_ok K Mem = ws_budget V"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(mm1-refine
							(list 'mt '(mEqTrd (mEqTrd (La1i (Teqcom ws_fstPr)) ws_fstEq) (La1i ws_fstPr))
								(list 'mt 'Teqcom (ws-ne 2 1)))) mm1-refine-value))))
		(theorem F pub ws_doEnd ((M B S class) (h1 #"ws_live S") (h2 #"ws_code S = mz"))
			#"ws_next M B S = ws_cEnd S"
			'(mEqTr (ws_ifT h1) (ws_ifT h2)))
		(theorem F pub ws_doC32
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tC32 I) R"))
			#"ws_next M B S = ws_cConst S"
			(ws-do 0))
		(theorem F pub ws_doC64
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tC64 I) R"))
			#"ws_next M B S = ws_cConst S"
			(ws-do 1))
		(theorem F pub ws_doA32
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tA32 I) R"))
			#"ws_next M B S = ws_cA32 S"
			(ws-do 2))
		(theorem F pub ws_doA64
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tA64 I) R"))
			#"ws_next M B S = ws_cA64 S"
			(ws-do 3))
		(theorem F pub ws_doS32
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tS32 I) R"))
			#"ws_next M B S = ws_cS32 S"
			(ws-do 4))
		(theorem F pub ws_doS64
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tS64 I) R"))
			#"ws_next M B S = ws_cS64 S"
			(ws-do 5))
		(theorem F pub ws_doE32
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tE32 I) R"))
			#"ws_next M B S = ws_cE32 S"
			(ws-do 6))
		(theorem F pub ws_doE64
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tE64 I) R"))
			#"ws_next M B S = ws_cE64 S"
			(ws-do 7))
		(theorem F pub ws_doZ32
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tZ32 I) R"))
			#"ws_next M B S = ws_cZ32 S"
			(ws-do 8))
		(theorem F pub ws_doZ64
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tZ64 I) R"))
			#"ws_next M B S = ws_cZ64 S"
			(ws-do 9))
		(theorem F pub ws_doGet
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tGet I) R"))
			#"ws_next M B S = ws_cGet S"
			(ws-do 10))
		(theorem F pub ws_doSet
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tSet I) R"))
			#"ws_next M B S = ws_cSet S"
			(ws-do 11))
		(theorem F pub ws_doBlock
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tBlock I) R"))
			#"ws_next M B S = ws_cBlock S"
			(ws-do 12))
		(theorem F pub ws_doLoop
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tLoop I) R"))
			#"ws_next M B S = ws_cLoop S"
			(ws-do 13))
		(theorem F pub ws_doBr
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tBr I) R"))
			#"ws_next M B S = ws_cBr S"
			(ws-do 14))
		(theorem F pub ws_doBrIf
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tBrIf I) R"))
			#"ws_next M B S = ws_cBrIf S"
			(ws-do 15))
		(theorem F pub ws_doCall
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tCall I) R"))
			#"ws_next M B S = ws_cCall M B S"
			(ws-do 16))
		(theorem F pub ws_doRet
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tRet I) R"))
			#"ws_next M B S = ws_cRet S"
			(ws-do 17))
		(theorem F pub ws_doLoad
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tLoad I) R"))
			#"ws_next M B S = ws_cLoad S"
			(ws-do 18))
		(theorem F pub ws_doStore
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tStore I) R"))
			#"ws_next M B S = ws_cStore S"
			(ws-do 19))
		(theorem F pub ws_doSize
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tSize I) R"))
			#"ws_next M B S = ws_cSize S"
			(ws-do 20))
		(theorem F pub ws_doIf
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tIf I) R"))
			#"ws_next M B S = ws_cIf S"
			(ws-do 21))
		(theorem F pub ws_doTail
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tTail I) R"))
			#"ws_next M B S = ws_cTail M B S"
			(ws-do 22))
		(theorem F pub ws_doGrow
			((M B S I R class) (h1 #"ws_live S") (h2 #"ws_code S = ws_cons (ws_inst ws_tGrow I) R"))
			#"ws_next M B S = ws_cGrow M S"
			(ws-do 23))
		(theorem F ws_liveCong ((A B class)) #"A = B -> (ws_live A <-> ws_live B)"
			(mm1-proof (ws-cw '(ws_live A) 'A)))
		(theorem F ws_nextCong ((M B S T class)) #"S = T -> ws_next M B S = ws_next M B T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26) (ws-cc '(ws_next M B S) 'S))))))
