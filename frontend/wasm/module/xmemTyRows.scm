# Transpiled once from R3.1.3/fg/xmemTyRows.mm1 at 53d8059; this is the source
(define-library (frontend wasm module xmemTyRows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module xmem) F) frontend/wasm/module/xmem:)
		(only (model wasm core cong) ws-unfold)
		(only (model wasm validation example) ws-xlt ws-xname ws-xun)
		(only (frontend wasm module xmemDefs) fgxm-seq fgxm-set))
	(export F fgxm-nth fgxm-or fgxm-simple fgxm-const fgxm-mem)
	(begin
		(define F (unit "frontend/wasm/module/xmemTyRows"))
		(import-unit F frontend/wasm/module/xmem:F)
		(def F fgxm_pairI () class #"seq_cons mz ws_xI32")
		(def F fgxm_row ((C A P O V Rc K U Q Fn class)) class
			#"ws_pr (ws_jdg ws_xG0 C A ws_xI32 P) (ws_aux O V Rc K U Q mz Fn)")
		(def F fgxm_r0 () class #"fgxm_row mz ws_xI32 fgxm_one mz mz mz bytes_empty mz mz mz")
		(def F fgxm_r1 () class
			#"fgxm_row fgxm_check ws_xI32 fgxm_one ws_tLoad (ws_pr mz fgxm_last) mz bytes_empty ws_xI32 fgxm_one mz")
		(def F fgxm_r2 () class
			#"fgxm_row fgxm_load ws_xI32 fgxm_one ws_tLoad ws_dtArg fgxm_check bytes_empty ws_xI32 fgxm_one mz")
		(def F fgxm_r3 () class
			#"fgxm_row fgxm_call ws_xI32 fgxm_one ws_tCall fgxm_one fgxm_load bytes_empty ws_xI32 fgxm_one fgxm_f1")
		(def F fgxm_r4 () class
			#"fgxm_row fgxm_addr bytes_empty fgxm_one ws_tC32 fgxm_one fgxm_call bytes_empty ws_xI32 fgxm_one mz")
		(def F fgxm_r5 () class
			#"fgxm_row fgxm_store fgxm_pairI fgxm_two ws_tStore ws_dtArg fgxm_addr bytes_empty bytes_empty fgxm_one mz")
		(def F fgxm_r6 () class
			#"fgxm_row fgxm_val ws_xI32 fgxm_two ws_tC32 u1 fgxm_store ws_xI32 fgxm_pairI fgxm_two mz")
		(def F fgxm_r7 () class
			#"fgxm_row fgxm_body bytes_empty fgxm_two ws_tC32 fgxm_one fgxm_val bytes_empty ws_xI32 fgxm_two mz")
		(def F fgxm_r8 () class #"fgxm_row ws_xRet ws_xI32 fgxm_one ws_tRet mz mz bytes_empty mz mz mz")
		(def F fgxm_r9 () class
			#"fgxm_row fgxm_helper bytes_empty fgxm_one ws_tGet mz ws_xRet bytes_empty ws_xI32 fgxm_one mz")
		(def F fgxm_rows () class
			#"seq_cons fgxm_r0 (seq_cons fgxm_r1 (seq_cons fgxm_r2 (seq_cons fgxm_r3 (seq_cons fgxm_r4 (seq_cons fgxm_r5 (seq_cons fgxm_r6 (seq_cons fgxm_r7 (seq_cons fgxm_r8 (seq_cons fgxm_r9 bytes_empty)))))))))")
		(define (fgxm-nth e k)
			(mm1-lazy
				(let ((%m6 (ws-xun e)))
					(cond
						((and (mm1-pair? %m6) (mm1-equal? (car %m6) 'seq_cons) (mm1-pair? (cdr %m6))
								(mm1-pair? (cdr (cdr %m6))) (mm1-null? (cdr (cdr (cdr %m6)))))
							(let* ((x (car (cdr %m6))) (s (car (cdr (cdr %m6)))))
								(if (= k 0) (tac-bind (fgxm-set x) (lambda (%v8) (tac-bind (fgxm-seq s) (lambda (%v9) (tac-return (list 'ws_nthCons0 %v8 %v9)))))) (tac-bind (fgxm-seq s) (lambda (%v10) (tac-bind (fgxm-nth s (- k 1)) (lambda (%v11) (tac-return (list 'ws_nthConsS %v10 %v11)))))))))
						(#true (let* ((e2 %m6)) (tac-bind (ws-unfold e2) (lambda (%v12) (fgxm-nth %v12 k)))))
						(else (mm1-error "match: no arm matches" %m6))))))
		(theorem F fgxm_seqD () #"seq_of fgxm_rows (ms fgxm_nine) seq_univ"
			(mm1-proof (fgxm-seq 'fgxm_rows)))
		(theorem F fgxm_n0 () #"ws_nth fgxm_rows mz fgxm_r0"
			(mm1-proof (fgxm-nth 'fgxm_rows 0)))
		(theorem F fgxm_n1 () #"ws_nth fgxm_rows fgxm_one fgxm_r1"
			(mm1-proof (fgxm-nth 'fgxm_rows 1)))
		(theorem F fgxm_n2 () #"ws_nth fgxm_rows fgxm_two fgxm_r2"
			(mm1-proof (fgxm-nth 'fgxm_rows 2)))
		(theorem F fgxm_n3 () #"ws_nth fgxm_rows (ms fgxm_two) fgxm_r3"
			(mm1-proof (fgxm-nth 'fgxm_rows 3)))
		(theorem F fgxm_n4 () #"ws_nth fgxm_rows ws_n4 fgxm_r4"
			(mm1-proof (fgxm-nth 'fgxm_rows 4)))
		(theorem F fgxm_n5 () #"ws_nth fgxm_rows fgxm_five fgxm_r5"
			(mm1-proof (fgxm-nth 'fgxm_rows 5)))
		(theorem F fgxm_n6 () #"ws_nth fgxm_rows (ms fgxm_five) fgxm_r6"
			(mm1-proof (fgxm-nth 'fgxm_rows 6)))
		(theorem F fgxm_n7 () #"ws_nth fgxm_rows ws_n7 fgxm_r7"
			(mm1-proof (fgxm-nth 'fgxm_rows 7)))
		(theorem F fgxm_n8 () #"ws_nth fgxm_rows ws_n8 fgxm_r8"
			(mm1-proof (fgxm-nth 'fgxm_rows 8)))
		(theorem F fgxm_n9 () #"ws_nth fgxm_rows fgxm_nine fgxm_r9"
			(mm1-proof (fgxm-nth 'fgxm_rows 9)))
		(theorem F fgxm_tys2 () #"ws_tys fgxm_pairI"
			'(!! ws_seqEx aux1 (ws_consSeq ws_tyI32 ws_xSeqI)))
		(theorem F fgxm_lastW () #"ws_w32 fgxm_last"
			'(ian (pSuccNat ws_fillNat) (ordTrans (pSuccNat ws_fillNat) fgxm_staleLast ws_pageLt32)))
		(theorem F fgxm_w32C ((A B class)) #"A = B -> (ws_w32 A <-> ws_w32 B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F fgxm_oneW () #"ws_w32 fgxm_one"
			'(ian (pSuccNat pZeroNat) (mpbi (word_ltCongL Tb10) ws_u1Lt32)))
		(theorem F fgxm_size2 () #"ws_len fgxm_pairI = fgxm_two"
			'(ws_lenOf (ws_consSeq ws_tyI32 ws_xSeqI)))
		(theorem F fgxm_pk21 () #"fgxm_two = ws_max (ws_len fgxm_pairI) fgxm_one"
			'(Teqcom
				(mEqTr (ws_maxEq fgxm_size2 mEqId)
					(ws_ifF (ws_ltAsym (pSuccNat pZeroNat) (ordLtSuccSelf (pSuccNat pZeroNat)))))))
		(theorem F fgxm_pk12 () #"fgxm_two = ws_max (ws_len ws_xI32) fgxm_two"
			'(Teqcom (mEqTr (ws_maxEq ws_xLenI mEqId) (ws_ifT (ordLtSuccSelf (pSuccNat pZeroNat))))))
		(theorem F fgxm_pk02 () #"fgxm_two = ws_max (ws_len bytes_empty) fgxm_two"
			`(Teqcom (mEqTr (ws_maxEq ws_lenEmpty mEqId) (ws_ifT ,(ws-xlt 0 2)))))
		(define (fgxm-or n k p) (if (= n 0) p (if (= k n) (list 'orr p) (list 'orl (fgxm-or (- n 1) k p)))))
		(define (fgxm-simple i ta tk op p peak)
			(list 'ws_rowOkI
				(list 'ws_ruleSimpleI ta 'ws_xTys1 tk (fgxm-or 16 op p)
					(list 'ws_beforeI (ws-xname "fgxm_n" (- i 1)) (ws-xlt (- i 1) i) 'ws_fstPr) peak)))
		(define (fgxm-const w) (list 'iani (list 'iani (list 'iani 'mEqId w) 'mEqId) 'mEqId))
		(define (fgxm-mem w)
			(list 'iani
				(list 'iani (list 'iani (list 'iani 'mEqId 'ws_fstPr) (list 'mpbir '(fgxm_w32C ws_sndPr) w))
					'mEqId) 'mEqId))
		(theorem F fgxm_ok0 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows mz fgxm_r0"
			'(ws_rowOkI
				(iani (iani (iani ws_xTys1 ws_xTys1) ws_xTys0)
					(orl @ orl @ orl @ orl @ orl @ ian (ian mEqId mEqId) (Teqcom ws_xLenI)))))
		(theorem F fgxm_ok1 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows fgxm_one fgxm_r1"
			(fgxm-simple 1 'ws_xTys1 'ws_xTys0 14 (fgxm-mem 'fgxm_lastW) 'ws_xPkI))
		(theorem F fgxm_ok2 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows fgxm_two fgxm_r2"
			(fgxm-simple 2 'ws_xTys1 'ws_xTys0 14 (fgxm-mem '(ian pZeroNat wasm_zeroLt32)) 'ws_xPkI))
		(theorem F fgxm_nHelp () #"ws_nth fgxm_fs fgxm_one fgxm_f1"
			(mm1-proof (fgxm-nth 'fgxm_fs 1)))
		(theorem F fgxm_nMain () #"ws_nth fgxm_fs mz fgxm_f0"
			(mm1-proof (fgxm-nth 'fgxm_fs 0)))
		(theorem F fgxm_ok3 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows (ms fgxm_two) fgxm_r3"
			(fgxm-simple 3 'ws_xTys1 'ws_xTys0 13
				'(ian
					(ian (ian mEqId fgxm_nHelp)
						(mEqTr (Teqcom ws_xAppI) (ws_appEq (Teqcom ws_getParams) mEqId)))
					(mEqTr (Teqcom ws_xAppI) (ws_appEq (Teqcom ws_getResults) mEqId))) 'ws_xPkI))
		(theorem F fgxm_ok4 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows ws_n4 fgxm_r4"
			(fgxm-simple 4 'ws_xTys0 'ws_xTys0 0 (fgxm-const 'fgxm_oneW) 'ws_xPkE))
		(theorem F fgxm_ok5 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows fgxm_five fgxm_r5"
			(fgxm-simple 5 'fgxm_tys2 'ws_xTys0 15 (fgxm-mem '(ian pZeroNat wasm_zeroLt32)) 'fgxm_pk21))
		(theorem F fgxm_ok6 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows (ms fgxm_five) fgxm_r6"
			(fgxm-simple 6 'ws_xTys1 'ws_xTys1 0 (fgxm-const '(ian tu1 ws_u1Lt32)) 'fgxm_pk12))
		(theorem F fgxm_ok7 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows ws_n7 fgxm_r7"
			(fgxm-simple 7 'ws_xTys0 'ws_xTys0 0 (fgxm-const 'fgxm_oneW) 'fgxm_pk02))
		(theorem F fgxm_ok8 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows ws_n8 fgxm_r8"
			'(ws_rowOkI @ ws_ruleRetI ws_xTys1 ws_xTys1 ws_xTys0 (Teqcom ws_xAppI) (Teqcom ws_xLenI)))
		(theorem F fgxm_ok9 () #"ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows fgxm_nine fgxm_r9"
			(fgxm-simple 9 'ws_xTys0 'ws_xTys0 10
				'(ian
					(ian
						(ian mEqId
							(mpbir (ws_nthCongL ws_xAppI)
								(ws_nthCons0 (ws_natSet pZeroNat) (! seq_emptySeq seq_univ)))) mEqId) mEqId)
				'ws_xPkE))))
