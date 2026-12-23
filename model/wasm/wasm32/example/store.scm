(define-library (model wasm wasm32 example store)
	(import (owl toplevel)
		(core file)
		(only (logic word lia) lia-mul)
		(only (model wasm wasm32 example small) w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-nset)
		(only (model wasm wasm32 example edge) w32ex-labelsSet w32ex-runSet)
		(only (model wasm wasm32 example sum) w32ex-sumSeq)
		(prefix (only (model wasm wasm32 example sum_steps) F) sum_steps:)
		(prefix (only (model wasm wasm32 example complete) F) complete:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/store"))
		(import-unit F sum_steps:F)
		(import-unit F complete:F)
		(define z w32ex-zero-set)
		(define two (w32ex-nset 2))
		(define (val n) `(xSetP ,(w32ex-nset 32) ,(w32ex-nset n)))
		(define (stack ns) (w32ex-vecSeq (map val ns)))
		(define before (w32ex-pairs '(ws_seqSet w32ex_pageSeq) z z))
		(define after (w32ex-pairs '(ws_seqSet w32ex_writtenSeq) z z))
		(define (code n) `(ws_seqSet ,(w32ex-sumSeq n)))
		(theorem F w32ex_successBody () #"w32_bodyOk w32ex_success mz (bytes_one u20) mz w32ex_sumCode"
			'(w32ex_sumBody w32ex_sumMem w32ex_pageLimits))
		(theorem F pub w32ex_successValid () #"wasm32_valid w32ex_success"
			`(w32ex_singleValid ,(code 7) w32ex_pageLimits w32ex_successBody))
		(theorem F w32ex_sumEntry () #"w32ex_here w32ex_success (w32ex_run (w32_store w32ex_page mz mz) w32ex_sumCode mz)"
			`(w32ex_ready ,(code 7) w32ex_pageLimits (ws_seqSet w32ex_pageSeq)
				(Teqcom (w32ex_repEq ,(lia-mul 1 65536))) w32ex_successBody))

		# Suffix lengths count down from seven. The store changes memory at length three.
		(define (frame g n ns) (w32ex-runSet g (code n) `(ws_seqSet ,(stack ns))))
		(define (push g n ns bits)
			`(w32ex_const ,g ,(w32ex-sumSeq n) ,(stack ns) ,z ,w32ex-labelsSet (xSetP ,two ,z) ,bits))
		(theorem F w32ex_reloaded ()
			#"w32ex_here w32ex_success (w32ex_run (w32_store w32ex_written mz mz) mz (seq_cons (w32_val u20 u2) mz))"
			(let ((s7 (frame before 7 '())) (s6 (frame before 6 '(0))) (s5 (frame before 5 '(1 0)))
					(s4 (frame before 4 '(1 1 0))) (s3 (frame before 3 '(2 0)))
					(s2 (frame after 2 '())) (s1 (frame after 1 '(0))) (s0 (frame after 0 '(2))))
				`(w32ex_silent ,s1 ,s0
					(w32ex_silent ,s2 ,s1
						(w32ex_silent ,s3 ,s2
							(w32ex_silent ,s4 ,s3
								(w32ex_silent ,s5 ,s4
									(w32ex_silent ,s6 ,s5
										(w32ex_silent ,s7 ,s6 w32ex_sumEntry ,(push before 6 '() 'w32ex_bitsZero))
										,(push before 5 '(0) 'w32ex_bitsOne))
									,(push before 4 '(1 0) 'w32ex_bitsOne))
								(w32ex_add ,before ,(w32ex-sumSeq 3)))
							(w32ex_writeStep ,(w32ex-sumSeq 2)))
						,(push after 1 '() 'w32ex_bitsZero))
					w32ex_readStep)))
		(theorem F pub w32ex_successTrace ()
			#"pr (w32_doneEvent (bytes_one (w32_val u20 u2))) mz e. wasm32_traces w32ex_success mz mz w32ex_query"
			`(w32ex_complete ,after w32ex_bitsTwo w32ex_reloaded))))
