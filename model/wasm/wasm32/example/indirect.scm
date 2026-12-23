(define-library (model wasm wasm32 example indirect)
	(import (owl toplevel)
		(core file)
		(only (model wasm wasm32 example small) w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-vecAt)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (model wasm wasm32 example edge) w32ex-bootSet w32ex-elementsSet w32ex-dataSet w32ex-labelsSet w32ex-runSet)
		(only (model wasm wasm32 example loop_cert) loop-target)
		(only (model wasm wasm32 example ind_program) ind-args ind-elems ind-funcs ind-code ind-tail ind-store)
		(only (model wasm wasm32 example ind_boot) ind-blank)
		(prefix (only (model wasm wasm32 example ind_admit) F) admit:)
		(prefix (only (model wasm wasm32 example ind_boot) F) boot:)
		(prefix (only (model wasm wasm32 example ind_call) F) call:)
		(prefix (only (model wasm wasm32 example complete) F) complete:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/indirect"))
		(import-unit F admit:F)
		(import-unit F boot:F)
		(import-unit F call:F)
		(import-unit F complete:F)
		(define z w32ex-zero-set)
		(define (vs xs) `(ws_seqSet ,(w32ex-vecSeq xs)))
		(define (run xs stack) (w32ex-runSet ind-store (vs xs) stack))
		(define (operand x) (vs (list `(xSetP ,(w32ex-nset 32) ,x))))
		(define entry (run ind-code z))
		(define dispatch (run ind-tail (operand z)))
		(define target (run loop-target z))
		(theorem F pub w32ex_indReady () #"w32ex_here w32ex_indModule (w32ex_run w32ex_indStore w32ex_indCode mz)"
			(let ((init (w32ex-bootSet z)) (allocated (w32ex-elementsSet ind-blank ind-elems))
					(installed (w32ex-elementsSet ind-store z)) (data (w32ex-dataSet ind-store)))
				`(w32ex_silent ,data ,entry
					(w32ex_silent ,installed ,data
						(w32ex_silent ,allocated ,installed
							(w32ex_silent ,init ,allocated
								(w32ex_reachZero ,init (w32ex_start w32ex_indValid w32ex_indLinked w32ex_indRequest))
								(w32ex_begin ,@ind-args ,ind-blank w32ex_indAlloc))
							w32ex_indInstall)
						(w32ex_advance ,ind-store))
					(w32ex_enter ,@ind-args ,ind-store ,(vs ind-code) ,(w32ex-vecAt ind-funcs 0)))))
		(define (literal rest bits)
			`(w32ex_const ,ind-store ,(w32ex-vecSeq rest) (! seq_emptySeq seq_univ)
				,z ,w32ex-labelsSet (xSetP ,(w32ex-nset 2) ,z) ,bits))
		(theorem F pub w32ex_indEntered () #"w32ex_here w32ex_indModule (w32ex_run w32ex_indStore w32ex_target mz)"
			`(w32ex_silent ,dispatch ,target
				(w32ex_silent ,entry ,dispatch w32ex_indReady ,(literal ind-tail 'w32ex_bitsZero))
				w32ex_indStep))
		(theorem F pub w32ex_indTrace ()
			#"pr (w32_doneEvent (bytes_one (w32_val u20 u1))) mz e. wasm32_traces w32ex_indModule mz mz w32ex_query"
			`(w32ex_complete ,ind-store w32ex_bitsOne
				(w32ex_silent ,target ,(w32ex-runSet ind-store z (operand (w32ex-nset 1))) w32ex_indEntered
					,(literal '() 'w32ex_bitsOne))))))
