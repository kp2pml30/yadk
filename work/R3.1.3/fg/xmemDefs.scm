# Transpiled once from R3.1.3/fg/xmemDefs.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fg xmemDefs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fe memWorld) F) R3.1.3/fe/memWorld:)
		(prefix (only (R3.1.1 stage R2.2-zf.1b tests control) F) R3.1.1/stage/R2.2-zf.1b/tests/control:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-unfold)
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xnat ws-xnk ws-xun))
	(export F fgxm-add fgxm-cost fgxm-set fgxm-seq)
	(begin
		(define F (unit "R3.1.3/fg/xmemDefs"))
		(import-unit F R3.1.3/fe/memWorld:F)
		(import-unit F R3.1.1/stage/R2.2-zf.1b/tests/control:F)
		(def F fgxm_one () class #"ms mz")
		(def F fgxm_two () class #"ms fgxm_one")
		(def F fgxm_five () class #"ms ws_n4")
		(def F fgxm_nine () class #"ms ws_n8")
		(def F fgxm_last () class #"ms ws_fill")
		(def F fgxm_check () class #"ws_cons (ws_inst ws_tLoad (ws_pr mz fgxm_last)) mz")
		(def F fgxm_load () class #"ws_cons (ws_inst ws_tLoad ws_dtArg) fgxm_check")
		(def F fgxm_call () class #"ws_cons (ws_inst ws_tCall fgxm_one) fgxm_load")
		(def F fgxm_addr () class #"ws_cons (ws_inst ws_tC32 fgxm_one) fgxm_call")
		(def F fgxm_store () class #"ws_cons (ws_inst ws_tStore ws_dtArg) fgxm_addr")
		(def F fgxm_val () class #"ws_cons (ws_inst ws_tC32 u1) fgxm_store")
		(def F fgxm_body () class #"ws_cons (ws_inst ws_tC32 fgxm_one) fgxm_val")
		(def F fgxm_helper () class #"ws_cons (ws_inst ws_tGet mz) ws_xRet")
		(def F fgxm_f0 () class #"ws_func ws_xI32 ws_xI32 bytes_empty fgxm_body fgxm_two")
		(def F fgxm_f1 () class #"ws_func ws_xI32 ws_xI32 bytes_empty fgxm_helper fgxm_one")
		(def F fgxm_fs () class #"seq_cons fgxm_f0 (seq_cons fgxm_f1 bytes_empty)")
		(def F fgxm_mod () class #"ws_module fgxm_fs fgxm_one bytes_empty")
		# The caller stores 1 at address 1. The identity helper returns that address; the final load uses the reloaded byte as its base
		(def F fgxm_mem () class #"seq_rep mz u10000")
		(def F fgxm_post () class #"ws_store1 fgxm_mem fgxm_one u1")
		(def F fgxm_inner () class
			#"ws_cons (ws_frame fgxm_one fgxm_load bytes_empty ws_xArgs mz fgxm_five) ws_xOuter")
		(def F fgxm_c ((C K M class)) class #"ws_run C K ws_xArgs mz ws_xOuter fgxm_five M")
		(def F fgxm_h ((C K class)) class #"ws_run C K ws_xArgs mz fgxm_inner fgxm_nine fgxm_post")
		(def F fgxm_start () class
			#"ws_run (ws_cons (ws_inst ws_tCall mz) mz) ws_xArgs bytes_empty mz mz mz fgxm_mem")
		(def F fgxm_s1 () class #"fgxm_c fgxm_body bytes_empty fgxm_mem")
		(def F fgxm_s2 () class #"fgxm_c fgxm_val ws_xArgs fgxm_mem")
		(def F fgxm_s3 () class #"fgxm_c fgxm_store (seq_cons u1 ws_xArgs) fgxm_mem")
		(def F fgxm_s4 () class #"fgxm_c fgxm_addr bytes_empty fgxm_post")
		(def F fgxm_s5 () class #"fgxm_c fgxm_call ws_xArgs fgxm_post")
		(def F fgxm_s6 () class #"fgxm_h fgxm_helper bytes_empty")
		(def F fgxm_s7 () class #"fgxm_h ws_xRet ws_xArgs")
		(def F fgxm_s8 () class #"fgxm_c fgxm_load ws_xArgs fgxm_post")
		(def F fgxm_s9 () class #"fgxm_c fgxm_check (seq_cons u1 bytes_empty) fgxm_post")
		(define (fgxm-add a b)
			(if (= b 0) (list 'pAdd0 (ws-xnk a))
				(list 'mEqTr (list 'pAddS (ws-xnk a) (ws-xnk (- b 1))) (list 'Tsuceq (fgxm-add a (- b 1))))))
		(define (fgxm-cost k)
			(list 'mEqTr 'ws_costFunc
				(list 'mEqTr '(pAddEq (pAddEq (pAddEq ws_xLenI ws_lenEmpty) mEqId) mEqId)
					(list 'mEqTr
						(list 'pAddEq (list 'mEqTr '(pAddEq (pAdd0 (pSuccNat pZeroNat)) mEqId) (fgxm-add 1 k))
							'mEqId) (fgxm-add (+ k 1) 2)))))
		(theorem F fgxm_cost0 () #"ws_cost fgxm_f0 = fgxm_five"
			(fgxm-cost 2))
		(theorem F fgxm_cost1 () #"ws_cost fgxm_f1 = ws_n4"
			(fgxm-cost 1))
		(theorem F fgxm_size () #"ws_memSize fgxm_mod = u10000"
			'(mEqTr (pMulEq ws_getPages mEqId) (Dmul11 (La1i tu10000) tru)))
		(theorem F fgxm_fit () #"ws_fits fgxm_mod"
			'(mpbir (ws_leCong (mEqTr (ws_lenEq ws_getData) ws_lenEmpty) fgxm_size)
				(ordNonzero (pSuccNat tu10000) (pPeano1 tu10000))))
		(theorem F fgxm_image () #"ws_image (ws_data fgxm_mod) (ws_memSize fgxm_mod) = fgxm_mem"
			'(mEqTr
				(ws_appEq ws_getData
					(ws_repEq
						(mEqTr (ws_minusEqN (mEqTr (ws_lenEq ws_getData) ws_lenEmpty))
							(ws_minusOf pZeroNat tu10000
								(mEqTr (Dadd01 (La1i tu10000) tru) (Teqcom fgxm_size))))))
				(ws_appEmptyL (ws_repSeqZ tu10000))))
		(theorem F fgxm_boot () #"ws_boot fgxm_mod ws_xArgs = fgxm_start"
			'(mEqTr (ws_bootAccept fgxm_fit) (ws_runEq mEqId mEqId mEqId mEqId mEqId mEqId fgxm_image)))
		(theorem F fgxm_rem () #"ws_rem u1 word_mod8 = u1"
			'(ws_remOf tu100 tu1 (word_remSmall tu100 tu1 ws_u1Lt8)))
		(theorem F fgxm_postSet () #"ws_isSet fgxm_post"
			`(ws_seqSet @ seq_writeSeq (ws_repSeqZ tu10000)
				(ws_oneSeqC (mpbir (ws_isSetCong fgxm_rem) (ws_natSet tu1))) (pSuccNat pZeroNat) ws_fillNat
				(mEqTr (Taddeq1 (mEqTr ,(fgxm-add 1 1) ws_two)) ws_fillPage)))
		(theorem F fgxm_memSet () #"ws_isSet fgxm_mem"
			'(ws_seqSet (ws_repSeqZ tu10000)))
		(define-values (fgxm-set fgxm-seq)
			(letrec
				((fgxm-set
						(lambda (e)
							(mm1-lazy
								(let ((%m6 (ws-xun e))) (cond ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'fgxm_mem) (mm1-null? (cdr %m6))) (tac-return 'fgxm_memSet)) ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'fgxm_post) (mm1-null? (cdr %m6))) (tac-return 'fgxm_postSet)) ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'u1) (mm1-null? (cdr %m6))) (tac-return '(ws_natSet tu1))) ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'ws_fill) (mm1-null? (cdr %m6))) (tac-return '(ws_natSet ws_fillNat))) ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'fgxm_last) (mm1-null? (cdr %m6))) (tac-return '(ws_natSet (pSuccNat ws_fillNat)))) ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'ws_pr) (mm1-pair? (cdr %m6)) (mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6))))) (let* ((a (car (cdr %m6))) (b (car (cdr (cdr %m6))))) (tac-bind (fgxm-set a) (lambda (%v8) (tac-bind (fgxm-set b) (lambda (%v9) (tac-return (list 'ws_prSet %v8 %v9)))))))) ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'seq_cons) (mm1-pair? (cdr %m6)) (mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6))))) (let* ((x (car (cdr %m6))) (s (car (cdr (cdr %m6))))) (tac-bind (fgxm-seq e) (lambda (%v10) (tac-return (list 'ws_seqSet %v10)))))) ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'mz) (mm1-null? (cdr %m6))) (tac-return '(ws_natSet pZeroNat))) ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'bytes_empty) (mm1-null? (cdr %m6))) (tac-return '(ws_natSet pZeroNat))) ((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'ms) (mm1-pair? (cdr %m6)) (mm1-null? (cdr (cdr %m6)))) (let* ((a (car (cdr %m6)))) (tac-bind (ws-xnat e) (lambda (%v11) (tac-return (list 'ws_natSet %v11)))))) (#true (let* ((e2 %m6)) (tac-bind (ws-unfold e2) (lambda (%v12) (fgxm-set %v12))))) (else (mm1-error "match: no arm matches" %m6)))))))
					(fgxm-seq
						(lambda (e)
							(mm1-lazy
								(let ((%m17 (ws-xun e))) (cond ((and (mm1-pair? %m17) (mm1-equal? (car %m17) 'bytes_empty) (mm1-null? (cdr %m17))) (tac-return '(! seq_emptySeq seq_univ))) ((and (mm1-pair? %m17) (mm1-equal? (car %m17) 'seq_cons) (mm1-pair? (cdr %m17)) (mm1-pair? (cdr (cdr %m17))) (mm1-null? (cdr (cdr (cdr %m17))))) (let* ((x (car (cdr %m17))) (s (car (cdr (cdr %m17))))) (tac-bind (tac-bind (fgxm-set x) (lambda (%v19) (tac-return (list 'ws_univ %v19)))) (lambda (%v20) (tac-bind (fgxm-seq s) (lambda (%v21) (tac-return (list 'ws_consSeq %v20 %v21)))))))) (#true (let* ((e2 %m17)) (tac-bind (ws-unfold e2) (lambda (%v22) (fgxm-seq %v22))))) (else (mm1-error "match: no arm matches" %m17))))))))
				(values fgxm-set fgxm-seq)))))
