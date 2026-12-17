# Transpiled once from R3.4a/fixL.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixL)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixT) F) R3.4a/fixT:)
		(prefix (only (R3.4a fixB) F) R3.4a/fixB:)
		(prefix (only (R3.4a fixN) F) R3.4a/fixN:)
		(prefix (only (R3.4a fixE) F) R3.4a/fixE:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 x xsLib) xs-atP xs-listP xs-range)
		(only (R3.4a dataD) r34d-by)
		(only (R3.4a fixB) r34f-sum))
	(export F r34f-elements r34f-tails r34f-ps r34f-at r34f-term)
	(begin
		(define F (unit "R3.4a/fixL"))
		(import-unit F R3.4a/fixT:F)
		(import-unit F R3.4a/fixB:F)
		(import-unit F R3.4a/fixN:F)
		(import-unit F R3.4a/fixE:F)
		(theorem F r34f_active () #"~ ws_fits r34f_mod"
			'(mtbir
				(ws_leCong
					(mEqTr (ws_lenEq ws_getData)
						(ws_lenOf (ws_consSeq (ws_univ (ws_natSet pZeroNat)) (! seq_emptySeq seq_univ))))
					(mEqTr (pMulEq ws_getPages mEqId) (Dmul01 (La1i tu10000) tru)))
				(mtbir (ordSucc pZeroNat pZeroNat) (ordZeroLeast pZeroNat))))
		(define r34f-elements
			'(r34t_entS (r34t_blkS fev_cRetS) (r34t_blkS fev_mzS) (r34t_blkS fev_cInvS) r34t_hzS r34t_hcS
				r34t_hrS))
		(define (r34f-tails es)
			(if (mm1-null? es) '(ir_czIsSet)
				(let* ((t (r34f-tails (cdr es)))) (cons (list 'ir_pairIsSet (car es) (car t)) t))))
		(define r34f-ps (list r34f-elements (r34f-tails r34f-elements)))
		(define (r34f-at j) (list 'Teqtr '(xi_k_bk_at_0 r34f_listing) (xs-atP r34f-ps j)))
		(define (r34f-term j eq)
			(list 'Teqtr (r34f-at j) (list 'ir_pairEq 'mEqId (list 'ir_pairEq 'mEqId eq))))
		(theorem F r34f_nb () #"bk_nb r34f_blocks = Tb1 (Tb1 u1)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) `(Teqtr (xi_k_bk_len_0 r34f_listing) (xi_listLen ,(xs-listP r34f-ps 7)))))
		(theorem F r34f_b0Size () #"bk_bsz r34f_blocks mz = Tb1 u2"
			(with-dummies (aux1) `(r34f_bszTrap r34t_aEntS ,(r34f-term 0 '(ws_ifF r34f_active)))))
		(theorem F r34f_b1Size () #"bk_bsz r34f_blocks u1 = Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1)))))"
			(with-dummies (aux1 aux2) `(r34f_bszRet fev_cRetS ,(r34f-term 1 '(fg_tmplRet fev_mzS fev_mzS)))))
		(theorem F r34f_b2Size () #"bk_bsz r34f_blocks u2 = Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))"
			(with-dummies (aux1 aux2 aux3) `(r34f_bszEnd fev_mzS ,(r34f-term 2 'fg_tmplEnd))))
		(theorem F r34f_b3Size () #"bk_bsz r34f_blocks (Tb1 u1) = Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 u1))))))"
			(with-dummies (aux1 aux2 aux3 aux4)
				`(r34f_bszCall fev_cInvS fev_setS fev_setS fev_setS fev_setS fev_setS fev_mzS
					,(r34f-term 3 '(fg_tmplCall fev_mzS fev_mzS r34f_f0 ws_prNe)))))
		(theorem F r34f_b4Size () #"bk_bsz r34f_blocks u4 = Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) `(r34f_bszZf r34t_aZfS ,(r34f-at 4))))
		(theorem F r34f_b5Size () #"bk_bsz r34f_blocks (Tb1 u2) = Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) `(r34f_bszCp r34t_aCpS ,(r34f-at 5))))
		(theorem F r34f_b6Size () #"bk_bsz r34f_blocks (Tb0 (Tb1 u1)) = Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) `(r34f_bszHRet r34t_aRetS ,(r34f-at 6))))
		(theorem F pub r34f_total () #"bk_total r34f_blocks = r34f_slots"
			(mm1-proof
				(let* ((sizes '(5 72 101 168 86 103 105)))
					(r34d-by
						(list 'Teqtr '(xi_k_bk_bs_1 r34f_nb)
							(nth 1
								(foldl (xs-range 0 7) '(0 xi_sumZero) (lambda (p j) (r34f-sum j 'xi_gBsz p (list (nth j sizes) (string->symbol (string-append "r34f_b" (mm1-string j) "Size"))))))))))))
		(theorem F pub r34f_layout () #"r34f_fits"
			'(r34f_boundOfSlots r34f_total))
		(theorem F pub r34f_inputs ()
			#"(((((ws_valid r34f_mod /\ fe_noMem r34f_mod) /\ fg_room r34f_mod mz (r34_depth r34f_mod)) /\ fg_stk (ws_params (fe_fn r34f_mod mz)) bytes_empty) /\ pNat mz) /\ paLT mz u20) /\ r34f_fits"
			'(iani
				(iani (iani (iani (iani (iani r34f_valid r34f_noMem) r34f_depthRoom) r34f_args) pZeroNat)
					r34f_exponent) r34f_layout))
		(theorem F pub r34f_accept ()
			#"bk_compile r34f_blocks r34f_data = bk_okv r34f_image /\ (a64_elf r34f_image /\ a64_start r34f_image x_entry)"
			'(r34f_acceptIf r34f_layout))
		(theorem F pub r34f_state () #"x_state r34f_image x_entry mz"
			'(r34f_stateIf r34f_layout))
		(theorem F pub r34f_headline
			((p r tr bit set) (bound c0 w c o set) (hp #"p = x_entry") (hr #"r = mz") (hb #"bit = u1"))
			#"a64_run r34f_image p r tr bit -> zEmpty tr /\ E. c0 E. w ((bk_init r34f_blocks r34f_data c0 w /\ fe_entry r34f_mod bytes_empty c0 w) /\ (ySafeAt (ir_machine word_V (fe_prog r34f_mod)) (ir_dom (fe_prog r34f_mod)) c0 /\ E. c E. o ((yReach (ir_machine word_V (fe_prog r34f_mod)) c0 c /\ yRun (ir_machine word_V (fe_prog r34f_mod)) c o /\ yExit word_V o bit) /\ (bit = u1 /\ fe_wTrap r34f_mod mz bytes_empty))))"
			'(r34f_refinesIf r34f_layout hp hr hb))))
