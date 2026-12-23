(define-library (model wasm wasm32 example loop)
	(import (owl toplevel)
		(core file)
		(only (model wasm wasm32 example small) w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (model wasm wasm32 example edge) w32ex-labelsSet w32ex-runSet)
		(only (model wasm wasm32 example loop_cert) loop-code loop-cycle loop-tail loop-target)
		(only (model wasm wasm32 example loop_admit) loop-store)
		(only (model wasm wasm32 example loop_control) loop-labels loop-return loop-inside)
		(prefix (only (model wasm wasm32 example loop_global) F) global:)
		(prefix (only (model wasm wasm32 example complete) F) complete:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/loop"))
		(import-unit F global:F)
		(import-unit F complete:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define (val x) `(xSetP ,(w32ex-nset 32) ,x))
		(define (vs xs) `(ws_seqSet ,(w32ex-vecSeq xs)))
		(define (start x) (loop-inside x (vs loop-cycle) z))
		(define (test x) (loop-inside z (vs (cdddr loop-cycle)) (vs (list (val x)))))
		# The literal supplies the new value above the old one. Only the old one
		# survives global.set, so br_if tests the value from the start of this pass.
		(theorem F w32ex_toTest ((X class) (bits #"yb_bits u20 X")
				(run #"w32ex_here w32ex_loopModule (w32ex_inside X w32ex_cycle mz)"))
			#"w32ex_here w32ex_loopModule (w32ex_test X)"
			(let* ((x '(xSetN (ax_mp bits (Lsyl anl anr)))) (old (list (val x)))
					(a (loop-inside x (vs (cdr loop-cycle)) (vs old)))
					(b (loop-inside x (vs (cddr loop-cycle)) (vs (cons (val z) old)))))
				`(w32ex_silent ,b ,(test x)
					(w32ex_silent ,a ,b
						(w32ex_silent ,(start x) ,a run (w32ex_globalRead bits ,(w32ex-vecSeq (cdr loop-cycle))))
						(w32ex_const ,(loop-store x) ,(w32ex-vecSeq (cddr loop-cycle)) ,(w32ex-vecSeq old)
							,z ,loop-labels ,loop-return w32ex_bitsZero))
					(w32ex_globalClear bits ,(w32ex-vecSeq (cdddr loop-cycle))))))
		(theorem F pub w32ex_restarted () #"w32ex_here w32ex_loopModule (w32ex_inside mz w32ex_cycle mz)"
			`(w32ex_silent ,(test one) ,(start z)
				(w32ex_toTest w32ex_bitsOne
					(w32ex_silent ,(w32ex-runSet (loop-store one) (vs loop-code) z) ,(start one) w32ex_loopReady w32ex_loopEnter))
				w32ex_backedge))
		(define empty (loop-inside z z z))
		(define store (loop-store z))
		(define tail (w32ex-runSet store (vs loop-tail) z))
		(define target (w32ex-runSet store (vs loop-target) z))
		(theorem F pub w32ex_loopExit () #"w32ex_here w32ex_loopModule (w32ex_run (w32ex_flagStore mz) w32ex_tail mz)"
			`(w32ex_silent ,empty ,tail
				(w32ex_silent ,(test z) ,empty (w32ex_toTest w32ex_bitsZero w32ex_restarted) w32ex_fallThrough)
				w32ex_loopLeave))
		(theorem F pub w32ex_tailEntered () #"w32ex_here w32ex_loopModule (w32ex_run (w32ex_flagStore mz) w32ex_target mz)"
			`(w32ex_silent ,tail ,target w32ex_loopExit (w32ex_directTail ,store ,(vs loop-target) w32ex_targetAt)))
		(theorem F pub w32ex_loopTrace ()
			#"pr (w32_doneEvent (bytes_one (w32_val u20 u1))) mz e. wasm32_traces w32ex_loopModule mz mz w32ex_query"
			`(w32ex_complete ,store w32ex_bitsOne
				(w32ex_silent ,target ,(w32ex-runSet store z (vs (list (val one)))) w32ex_tailEntered
					(w32ex_const ,store (! seq_emptySeq seq_univ) (! seq_emptySeq seq_univ)
						,z ,w32ex-labelsSet ,loop-return w32ex_bitsOne))))))
