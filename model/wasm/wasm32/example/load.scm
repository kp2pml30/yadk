(define-library (model wasm wasm32 example load)
	(import (owl toplevel)
		(core file)
		(only (model wasm wasm32 example vec) w32ex-nat w32ex-lt w32ex-vecSeq w32ex-vecAt)
		(only (model wasm wasm32 example cert) w32ex-rows)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-nset)
		(prefix (only (model wasm wasm32 example body) F) body:)
		(prefix (only (model wasm wasm32 example i32) F) i32:))
	(export F w32ex-load-seq)
	(begin
		(define F (unit "model/wasm/wasm32/example/load"))
		(import-unit F body:F)
		(import-unit F i32:F)

		(def F w32ex_loadCode () class
			#"seq_cons (w32_const u20 mz) (seq_cons (w32_load u20 u4 mz mz mz) mz)")
		# The end judgment, then the load and finally the whole body.
		(def F local w32ex_loadRows () class
			#"seq_cons (w32_jdg (bytes_one (bytes_one u20)) mz (bytes_one u20) (bytes_one u20)) (seq_cons (w32_jdg (bytes_one (bytes_one u20)) (seq_cons (w32_load u20 u4 mz mz mz) mz) (bytes_one u20) (bytes_one u20)) (seq_cons (w32_jdg (bytes_one (bytes_one u20)) w32ex_loadCode mz (bytes_one u20)) mz))")
		(define z (w32ex-nset 0))
		(define t (w32ex-nset 32))
		(define r `(xOneSet ,t))
		(define b `(xOneSet ,r))
		(define bv `(w32ex_vecOf (w32ex_oneSeq ,r)))
		(define rv `(w32ex_vecOf (w32ex_oneSeq ,t)))
		(define load (w32ex-pairs (w32ex-nset 1) z t (w32ex-nset 4) z z z))
		(define addr (w32ex-pairs z z t z))
		(define code (list addr load))
		(define w32ex-load-seq (w32ex-vecSeq code))
		(define tail (w32ex-vecSeq (cdr code)))
		(define rows
			(list (w32ex-pairs b z r r) (w32ex-pairs b `(ws_seqSet ,tail) r r)
				(w32ex-pairs b `(ws_seqSet ,w32ex-load-seq) z r)))
		(define table (w32ex-vecSeq rows))
		(define (rowAt n) (w32ex-vecAt rows n))
		(define (prior n rest)
			`(w32ex_next (w32ex_dropCons ,rest) (ws_appEmptyR (w32ex_oneSeq ,t))
				(w32ex_priorI ,(w32ex-nat n) ,(w32ex-lt n (+ n 1)) ,(rowAt n))))
		(theorem F w32ex_loadChecks ((M A H class) (i j set)
				(mem #"w32_memLimits M A H") (ok #"w32_limitsOk A H"))
			#"bytes_at w32ex_loadRows i j -> w32_rowOk M mz (bytes_one u20) w32ex_loadRows i j"
			(w32ex-rows table (map rowAt '(0 1 2))
				(list `(w32ex_endRow ,bv w32ex_i32Stack)
					`(w32ex_effectRow ,bv (w32ex_vecOf ,tail) w32ex_i32Stack w32ex_i32Stack
						,load ,(w32ex-vecAt (cdr code) 0) (w32ex_loadEffect mem ok) ,r ,r ,z
						(w32ex_popAll ,rv w32ex_i32Stack) ,(prior 0 (w32ex-vecSeq '())))
					`(w32ex_effectRow ,bv (w32ex_vecOf ,w32ex-load-seq) w32ex_emptyStack w32ex_i32Stack
						,addr ,(w32ex-vecAt code 0) (w32ex_constEffect w32ex_bitsZero) ,z ,r ,z
						(w32ex_popAll (w32ex_vecOf (! seq_emptySeq seq_univ)) w32ex_emptyStack) ,(prior 1 tail)))))
		(theorem F pub w32ex_loadBody ((M A H class) (mem #"w32_memLimits M A H") (ok #"w32_limitsOk A H"))
			#"w32_bodyOk M mz (bytes_one u20) mz w32ex_loadCode"
			`(! w32ex_bodyI M w32ex_loadCode w32ex_loadRows (ms (ms mz))
				w32ex_i32Widths (w32ex_vecOf ,table) ,(w32ex-nat 2) ,(rowAt 2)
				(!! ax_gen i @ !! ax_gen j (w32ex_loadChecks mem ok))))))
