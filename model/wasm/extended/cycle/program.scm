# Transpiled once from R2.2-zf.2a/cycle/program.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended cycle program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended run host) F) model/wasm/extended/run/host:)
		(only (model wasm core cong) ws-cc ws-unfold))
	(export F ws-cy-natp ws-cy-seqp ws-cy-setp)
	(begin
		(define F (unit "model/wasm/extended/cycle/program"))
		(import-unit F model/wasm/extended/run/host:F)
		# R2.2-slice2 `cycle/tail.wat`: `$a` is `return_call $b`, `$b` (one i32 local) is `return_call $a`; peak 0
		(def F ws_cyAcode () class #"ws_cons (ws_inst ws_tTail (ms mz)) mz")
		(def F ws_cyBcode () class #"ws_cons (ws_inst ws_tTail mz) mz")
		(def F ws_cyA () class #"ws_func bytes_empty bytes_empty bytes_empty ws_cyAcode mz")
		(def F ws_cyB () class #"ws_func bytes_empty bytes_empty (seq_cons mz bytes_empty) ws_cyBcode mz")
		# Functions `$a` (export 0) and `$b`, one page of at most one, no data
		(def F ws_cyM () class
			#"ws_module (seq_cons ws_cyA (seq_cons ws_cyB bytes_empty)) (ms mz) (ms mz) bytes_empty")
		(def F ws_cyOct () class #"ws_image bytes_empty (ws_memSize ws_cyM)")
		(def F ws_cyMem () class #"ws_memory (ms mz) ws_cyOct")
		# The root caller frame pushed by the invocation `call 0`; every `return_call` keeps it
		(def F ws_cyFrames () class #"ws_cons (ws_frame mz mz bytes_empty bytes_empty mz mz) mz")
		(def F ws_cyStart () class
			#"ws_run (ws_cons (ws_inst ws_tCall mz) mz) bytes_empty bytes_empty mz mz mz ws_cyMem")
		(def F ws_cyAtA () class
			#"ws_run ws_cyAcode bytes_empty bytes_empty mz ws_cyFrames (ms (ms mz)) ws_cyMem")
		(def F ws_cyAtB () class
			#"ws_run ws_cyBcode bytes_empty (seq_rep mz (ms mz)) mz ws_cyFrames (ms (ms (ms mz))) ws_cyMem")
		(define (ws-cy-natp e)
			(mm1-lazy
				(let ((%m3 e))
					(cond ((and (pair? %m3) (equal? (car %m3) 'mz) (null? (cdr %m3))) (tac-return 'pZeroNat))
						((and (pair? %m3) (equal? (car %m3) 'ms) (pair? (cdr %m3)) (null? (cdr (cdr %m3))))
							(let* ((a (car (cdr %m3))))
								(tac-bind (ws-cy-natp a) (lambda (%v5) (tac-return (list 'pSuccNat %v5))))))
						(#true (tac-bind (ws-unfold e) (lambda (%v6) (ws-cy-natp %v6))))
						(else (mm1-error "match: no arm matches" %m3))))))
		(define-values (ws-cy-seqp ws-cy-setp)
			(letrec
				((ws-cy-seqp
						(lambda (e)
							(mm1-lazy
								(let ((%m12 e)) (cond ((and (pair? %m12) (equal? (car %m12) 'bytes_empty) (null? (cdr %m12))) (tac-return '(seq_emptySeq))) ((and (pair? %m12) (equal? (car %m12) 'seq_cons) (pair? (cdr %m12)) (pair? (cdr (cdr %m12))) (null? (cdr (cdr (cdr %m12))))) (let* ((x (car (cdr %m12))) (s (car (cdr (cdr %m12))))) (tac-bind (tac-bind (ws-cy-setp x) (lambda (%v14) (tac-return (list 'ws_univ %v14)))) (lambda (%v15) (tac-bind (ws-cy-seqp s) (lambda (%v16) (tac-return (list 'ws_consSeq %v15 %v16)))))))) ((and (pair? %m12) (equal? (car %m12) 'seq_rep) (pair? (cdr %m12)) (pair? (car (cdr %m12))) (equal? (car (car (cdr %m12))) 'mz) (null? (cdr (car (cdr %m12)))) (pair? (cdr (cdr %m12))) (null? (cdr (cdr (cdr %m12))))) (let* ((n (car (cdr (cdr %m12))))) (tac-bind (ws-cy-natp n) (lambda (%v17) (tac-return (list 'ws_repSeqZ %v17)))))) (#true (tac-bind (ws-unfold e) (lambda (%v18) (ws-cy-seqp %v18)))) (else (mm1-error "match: no arm matches" %m12)))))))
					(ws-cy-setp
						(lambda (e)
							(mm1-lazy
								(let ((%m25 e)) (cond ((and (pair? %m25) (equal? (car %m25) 'mz) (null? (cdr %m25))) (tac-return '(ws_natSet pZeroNat))) ((and (pair? %m25) (equal? (car %m25) 'bytes_empty) (null? (cdr %m25))) (tac-return '(ws_natSet pZeroNat))) ((and (pair? %m25) (equal? (car %m25) 'ms) (pair? (cdr %m25)) (null? (cdr (cdr %m25)))) (tac-bind (ws-cy-natp e) (lambda (%v27) (tac-return (list 'ws_natSet %v27))))) ((and (pair? %m25) (equal? (car %m25) 'ws_pr) (pair? (cdr %m25)) (pair? (cdr (cdr %m25))) (null? (cdr (cdr (cdr %m25))))) (let* ((a (car (cdr %m25))) (b (car (cdr (cdr %m25))))) (tac-bind (ws-cy-setp a) (lambda (%v28) (tac-bind (ws-cy-setp b) (lambda (%v29) (tac-return (list 'ws_prSet %v28 %v29)))))))) ((and (pair? %m25) (equal? (car %m25) 'seq_cons) (pair? (cdr %m25)) (pair? (cdr (cdr %m25))) (null? (cdr (cdr (cdr %m25))))) (tac-bind (ws-cy-seqp e) (lambda (%v30) (tac-return (list 'ws_seqSet %v30))))) ((and (pair? %m25) (equal? (car %m25) 'seq_rep) (pair? (cdr %m25)) (pair? (cdr (cdr %m25))) (null? (cdr (cdr (cdr %m25))))) (tac-bind (ws-cy-seqp e) (lambda (%v31) (tac-return (list 'ws_seqSet %v31))))) ((and (pair? %m25) (equal? (car %m25) 'ws_cyMem) (null? (cdr %m25))) (tac-return 'ws_cyMemSet)) (#true (tac-bind (ws-unfold e) (lambda (%v32) (ws-cy-setp %v32)))) (else (mm1-error "match: no arm matches" %m25))))))))
				(values ws-cy-seqp ws-cy-setp)))
		(theorem F ws_cySizeNat () #"pNat (ws_memSize ws_cyM)"
			'(pMulNat (mpbir (bNatCong ws_getPages) (pSuccNat pZeroNat)) tu10000))
		(theorem F ws_cyOctEq () #"ws_cyOct = seq_rep mz (ws_memSize ws_cyM)"
			'(mEqTr
				(ws_appEq mEqId
					(ws_repEq
						(mEqTr (ws_minusEqN ws_lenEmpty)
							(ws_minusOf pZeroNat ws_cySizeNat (Dadd01 (La1i ws_cySizeNat) tru)))))
				(ws_appEmptyL (ws_repSeqZ ws_cySizeNat))))
		(theorem F ws_cyMemSet () #"ws_isSet ws_cyMem"
			'(ws_prSet (ws_natSet (pSuccNat pZeroNat))
				(mpbir (ws_isSetCong ws_cyOctEq) (ws_seqSet (ws_repSeqZ ws_cySizeNat)))))
		(theorem F ws_cyASet () #"ws_isSet ws_cyA"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-cy-setp '(ws_cyA)) (lambda (%v33) (mm1-refine %v33)))
						mm1-refine-value))))
		(theorem F ws_cyBSet () #"ws_isSet ws_cyB"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-cy-setp '(ws_cyB)) (lambda (%v34) (mm1-refine %v34)))
						mm1-refine-value))))
		(theorem F ws_cyStartSet () #"ws_isSet ws_cyStart"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-cy-setp '(ws_cyStart)) (lambda (%v35) (mm1-refine %v35)))
						mm1-refine-value))))
		(theorem F ws_cyAtASet () #"ws_isSet ws_cyAtA"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-cy-setp '(ws_cyAtA)) (lambda (%v36) (mm1-refine %v36)))
						mm1-refine-value))))
		(theorem F ws_cyAtBSet () #"ws_isSet ws_cyAtB"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-cy-setp '(ws_cyAtB)) (lambda (%v37) (mm1-refine %v37)))
						mm1-refine-value))))
		(theorem F ws_cyBudgetSet () #"ws_isSet (ws_budget ws_cyMem)"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind (ws-cy-setp '(ws_budget (ws_cyMem))) (lambda (%v38) (mm1-refine %v38)))
						mm1-refine-value))))
		(theorem F ws_cyOneSeq () #"seq_of (seq_cons mz bytes_empty) (ms mz) seq_univ"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind (ws-cy-seqp '(seq_cons (mz) (bytes_empty)))
							(lambda (%v39) (mm1-refine %v39))) mm1-refine-value))))
		# WF6 costs: `0 + 0 + 0 + 2` and `0 + 1 + 0 + 2` slots
		(theorem F pub ws_cyCostA () #"ws_cost ws_cyA = ms (ms mz)"
			'(mEqTr ws_costFunc @ mEqTr (pAddEq (pAddEq (pAddEq ws_lenEmpty ws_lenEmpty) mEqId) mEqId) @ mEqTr
				(pAddEq (mEqTr (pAddEq (pAdd0 pZeroNat) mEqId) (pAdd0 pZeroNat)) mEqId)
				(Dadd01 (La1i (pSuccNat @ pSuccNat pZeroNat)) tru)))
		(theorem F pub ws_cyCostB () #"ws_cost ws_cyB = ms (ms (ms mz))"
			'(mEqTr ws_costFunc @ mEqTr
				(pAddEq (pAddEq (pAddEq ws_lenEmpty (ws_lenOf ws_cyOneSeq)) mEqId) mEqId) @ mEqTr
				(pAddEq
					(mEqTr (pAddEq (Dadd01 (La1i (pSuccNat pZeroNat)) tru) mEqId) (pAdd0 (pSuccNat pZeroNat)))
					mEqId) (Dadd11 (La1i (pSuccNat @ pSuccNat pZeroNat)) tru)))
		(theorem F pub ws_cyFuncA () #"ws_at (ws_funcs ws_cyM) mz = ws_cyA"
			'(mEqTr (ws_atEq ws_getFuncs mEqId)
				(ws_atCons0 ws_cyASet (ws_consSeq (ws_univ ws_cyBSet) (! seq_emptySeq seq_univ)))))
		(theorem F pub ws_cyFuncB () #"ws_at (ws_funcs ws_cyM) (ms mz) = ws_cyB"
			'(mEqTr (ws_atEq ws_getFuncs mEqId) @ mEqTr
				(ws_atConsS pZeroNat (ws_consSeq (ws_univ ws_cyBSet) (! seq_emptySeq seq_univ)))
				(ws_atCons0 ws_cyBSet (! seq_emptySeq seq_univ))))
		# 4.4: the module's memory fits, and invocation of export 0 with no arguments is `ws_cyStart`
		(theorem F ws_cyImageEqD ((D E Z class)) #"D = E -> ws_image D Z = ws_image E Z"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cc '(ws_image D Z) 'D))))
		(theorem F pub ws_cyFits () #"ws_fits ws_cyM"
			'(mpbir (ws_leCong (mEqTr (ws_lenEq ws_getData) ws_lenEmpty) mEqId)
				(ordNonzero (pSuccNat ws_cySizeNat) (pPeano1 ws_cySizeNat))))
		(theorem F pub ws_cyBoot () #"ws_boot ws_cyM bytes_empty = ws_cyStart"
			'(mEqTr (ws_bootAccept ws_cyFits)
				(ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId
					(ws_memoryEq ws_getPages (ws_cyImageEqD ws_getData)))))))
