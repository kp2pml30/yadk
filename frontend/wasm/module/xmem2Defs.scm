# Transpiled once from R3.1.3/fg/xmem2Defs.mm1 at 53d8059; this is the source
(define-library (frontend wasm module xmem2Defs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module xmem) F) frontend/wasm/module/xmem:)
		(only (model wasm core cong) ws-unfold)
		(only (model wasm validation example) ws-xun)
		(only (frontend wasm module xmemDefs) fgxm-add fgxm-cost fgxm-seq fgxm-set))
	(export F fg2-set fg2-seq)
	(begin
		(define F (unit "frontend/wasm/module/xmem2Defs"))
		(import-unit F frontend/wasm/module/xmem:F)
		(def F fg2_ret () class #"ws_cons (ws_inst ws_tC32 mz) mz")
		(def F fg2_store () class #"ws_cons (ws_inst ws_tStore ws_dtArg) fg2_ret")
		(def F fg2_val () class #"ws_cons (ws_inst ws_tC32 u1) fg2_store")
		(def F fg2_body () class #"ws_cons (ws_inst ws_tC32 mz) fg2_val")
		(def F fg2_main () class #"ws_func ws_xI32 ws_xI32 bytes_empty fgxm_addr fgxm_one")
		(def F fg2_help () class #"ws_func ws_xI32 ws_xI32 bytes_empty fg2_body fgxm_two")
		(def F fg2_fs () class #"seq_cons fg2_main (seq_cons fg2_help bytes_empty)")
		(def F fg2_mod () class #"ws_module fg2_fs fgxm_one bytes_empty")
		# The helper stores 1 at address 0, then returns 0 as the caller's reload address
		(def F fg2_post () class #"ws_store1 fgxm_mem mz u1")
		(def F fg2_swap () class #"ws_store1 fgxm_mem u1 mz")
		(def F fg2_inner () class
			#"ws_cons (ws_frame fgxm_one fgxm_load bytes_empty ws_xArgs mz ws_n4) ws_xOuter")
		(def F fg2_c ((C K M class)) class #"ws_run C K ws_xArgs mz ws_xOuter ws_n4 M")
		(def F fg2_h ((C K M class)) class #"ws_run C K ws_xArgs mz fg2_inner fgxm_nine M")
		(def F fg2_loaded () class #"seq_cons u1 bytes_empty")
		(def F fg2_pair () class #"seq_cons u1 ws_xZero")
		(theorem F fg2_cost0 () #"ws_cost fg2_main = ws_n4"
			(fgxm-cost 1))
		(theorem F fg2_cost1 () #"ws_cost fg2_help = fgxm_five"
			(fgxm-cost 2))
		(theorem F fg2_size () #"ws_memSize fg2_mod = u10000"
			'(mEqTr (pMulEq ws_getPages mEqId) (Dmul11 (La1i tu10000) tru)))
		(theorem F fg2_fit () #"ws_fits fg2_mod"
			'(mpbir (ws_leCong (mEqTr (ws_lenEq ws_getData) ws_lenEmpty) fg2_size)
				(ordNonzero (pSuccNat tu10000) (pPeano1 tu10000))))
		(theorem F fg2_image () #"ws_image (ws_data fg2_mod) (ws_memSize fg2_mod) = fgxm_mem"
			'(mEqTr
				(ws_appEq ws_getData
					(ws_repEq
						(mEqTr (ws_minusEqN (mEqTr (ws_lenEq ws_getData) ws_lenEmpty))
							(ws_minusOf pZeroNat tu10000 (mEqTr (Dadd01 (La1i tu10000) tru) (Teqcom fg2_size))))))
				(ws_appEmptyL (ws_repSeqZ tu10000))))
		(theorem F fg2_boot () #"ws_boot fg2_mod ws_xArgs = fgxm_start"
			'(mEqTr (ws_bootAccept fg2_fit) (ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId fg2_image)))
		(theorem F fg2_postSet () #"ws_isSet fg2_post"
			`(ws_seqSet @ seq_writeSeq (ws_repSeqZ tu10000)
				(ws_oneSeqC (mpbir (ws_isSetCong fgxm_rem) (ws_natSet tu1))) pZeroNat (pSuccNat ws_fillNat)
				(mEqTr (Taddeq1 ,(fgxm-add 0 1)) fgxm_end)))
		(theorem F fg2_swapSet () #"ws_isSet fg2_swap"
			`(ws_seqSet @ seq_writeSeq (ws_repSeqZ tu10000)
				(ws_oneSeqC (ws_remSet tu100 wasm_zeroLt8 pZeroNat)) tu1 ws_fillNat
				(mEqTr (Taddeq1 (mEqTr (pAddEq Tb10 mEqId) (mEqTr ,(fgxm-add 1 1) ws_two))) ws_fillPage)))
		(define-values (fg2-set fg2-seq)
			(letrec
				((fg2-set
						(lambda (e)
							(mm1-lazy
								(let ((%m5 (ws-xun e))) (cond ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'fg2_post) (mm1-null? (cdr %m5))) (tac-return 'fg2_postSet)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'fg2_swap) (mm1-null? (cdr %m5))) (tac-return 'fg2_swapSet)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'fgxm_mem) (mm1-null? (cdr %m5))) (tac-return 'fgxm_memSet)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ws_pr) (mm1-pair? (cdr %m5)) (mm1-pair? (cdr (cdr %m5))) (mm1-null? (cdr (cdr (cdr %m5))))) (let* ((a (car (cdr %m5))) (b (car (cdr (cdr %m5))))) (tac-bind (fg2-set a) (lambda (%v7) (tac-bind (fg2-set b) (lambda (%v8) (tac-return (list 'ws_prSet %v7 %v8)))))))) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'seq_cons) (mm1-pair? (cdr %m5)) (mm1-pair? (cdr (cdr %m5))) (mm1-null? (cdr (cdr (cdr %m5))))) (let* ((x (car (cdr %m5))) (s (car (cdr (cdr %m5))))) (tac-bind (fg2-seq e) (lambda (%v9) (tac-return (list 'ws_seqSet %v9)))))) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'fgxm_last) (mm1-null? (cdr %m5))) (fgxm-set e)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'u1) (mm1-null? (cdr %m5))) (fgxm-set e)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'mz) (mm1-null? (cdr %m5))) (fgxm-set e)) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'ms) (mm1-pair? (cdr %m5)) (mm1-null? (cdr (cdr %m5)))) (let* ((a (car (cdr %m5)))) (fgxm-set e))) ((and (mm1-pair? %m5) (mm1-equal? (car %m5) 'bytes_empty) (mm1-null? (cdr %m5))) (fgxm-set e)) (#true (let* ((e2 %m5)) (tac-bind (ws-unfold e2) (lambda (%v10) (fg2-set %v10))))) (else (mm1-error "match: no arm matches" %m5)))))))
					(fg2-seq
						(lambda (e)
							(mm1-lazy
								(let ((%m15 (ws-xun e))) (cond ((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'bytes_empty) (mm1-null? (cdr %m15))) (tac-return '(! seq_emptySeq seq_univ))) ((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'seq_cons) (mm1-pair? (cdr %m15)) (mm1-pair? (cdr (cdr %m15))) (mm1-null? (cdr (cdr (cdr %m15))))) (let* ((x (car (cdr %m15))) (s (car (cdr (cdr %m15))))) (tac-bind (tac-bind (fg2-set x) (lambda (%v17) (tac-return (list 'ws_univ %v17)))) (lambda (%v18) (tac-bind (fg2-seq s) (lambda (%v19) (tac-return (list 'ws_consSeq %v18 %v19)))))))) (#true (let* ((e2 %m15)) (tac-bind (ws-unfold e2) (lambda (%v20) (fg2-seq %v20))))) (else (mm1-error "match: no arm matches" %m15))))))))
				(values fg2-set fg2-seq)))
		(theorem F fg2_at0 () #"ws_at (ws_funcs fg2_mod) mz = fg2_main"
			(mm1-proof
				(tac-bind
					(tac-bind (fgxm-set 'fg2_main)
						(lambda (%v21)
							(tac-bind (fgxm-seq '(seq_cons (fg2_help) (bytes_empty)))
								(lambda (%v22) (tac-return (list 'ws_atCons0 %v21 %v22))))))
					(lambda (%v23) (tac-return (list 'mEqTr '(ws_atEq ws_getFuncs mEqId) %v23))))))
		(theorem F fg2_at1 () #"ws_at (ws_funcs fg2_mod) fgxm_one = fg2_help"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind (fgxm-seq '(seq_cons (fg2_help) (bytes_empty)))
							(lambda (%v24) (tac-return (list 'ws_atConsS 'pZeroNat %v24))))
						(lambda (%v26)
							(tac-bind
								(tac-bind (fgxm-set 'fg2_help) (lambda (%v25) (tac-return (list 'ws_atCons0 %v25 '(! seq_emptySeq seq_univ)))))
								(lambda (%v27) (tac-return (list 'mEqTr %v26 %v27))))))
					(lambda (%v28) (tac-return (list 'mEqTr '(ws_atEq ws_getFuncs mEqId) %v28))))))))
