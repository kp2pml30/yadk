# Transpiled once from R3.1.3/fg/xmemTy.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fg xmemTy)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg xmemTyRows) F) R3.1.3/fg/xmemTyRows:)
		(prefix (only (R3.1.3 stage R3.1.2 fg xreB) F) R3.1.3/stage/R3.1.2/fg/xreB:)
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xlt ws-xname ws-xnk ws-xseq)
		(only (R3.1.3 fg xmemDefs) fgxm-seq fgxm-set)
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-app))
	(export F fgxm-cases fgxm-cases%m fgxm-rowAt fgxm-capAt fgxm-der)
	(begin
		(define F (unit "R3.1.3/fg/xmemTy"))
		(import-unit F R3.1.3/fg/xmemTyRows:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/xreB:F)
		(define (fgxm-cases k f)
			(if (< k 0) '(La1i (absurd bytes_noZeroIndex))
				(list 'ws_caseStep (ws-xnk k) (f k) (fgxm-cases (- k 1) f))))
		(define (fgxm-cases%m k f)
			(mm1-lazy
				(if (< k 0) (tac-return '(La1i (absurd bytes_noZeroIndex)))
					(tac-bind (mm1-call f k)
						(lambda (%v1)
							(tac-bind (fgxm-cases%m (- k 1) f)
								(lambda (%v2) (tac-return (list 'ws_caseStep (ws-xnk k) %v1 %v2)))))))))
		(define (fgxm-rowAt k) (list 'ws_rowOkAt 'fgxm_seqD (ws-xname "fgxm_n" k) (ws-xname "fgxm_ok" k)))
		(define (fgxm-capAt k)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (ws-xseq 'ws_xG0) (lambda (%v10) (tac-return (list 'ws_lenOf %v10)))) (lambda (%v11) (tac-return (list 'mEqTr '(ws_lenEq (mEqTr (ws_fstEq ws_fstPr) ws_fstPr)) %v11)))) (lambda (%v12) (tac-return (list 'ws_leCong %v12 'mEqId))))
								(lambda (%v13) (tac-return (list 'mpbir %v13 (ws-xlt 1 3)))))
							(lambda (%v14) (tac-return (list 'La1i %v14))))
						(lambda (%v15)
							(tac-return
								(list 'mpbird (list 'Lsyl 'fgx_capC (list 'Lmpd 'anr (list 'Lmpd 'anl (list 'La1i (list 'ax_mp 'fgxm_seqD (list 'ax_mp (ws-xname "fgxm_n" k) 'ws_nthAt)))))) %v15))))
					(lambda (%v16) (tac-return (list 'exp %v16))))))
		(theorem F fgxm_certRows ((i r set))
			#"bytes_at fgxm_rows i r -> ws_rowOk fgxm_fs ws_xL ws_xI32 fgxm_rows i r"
			`(Lmpd (Lsyl anl (seq_bound fgxm_seqD)) ,(fgxm-cases 9 fgxm-rowAt)))
		(theorem F fgxm_cert () #"ws_cert fgxm_fs ws_xL ws_xI32 fgxm_rows"
			(fresh '(ian (ws_seqEx fgxm_seqD) (!! ax_gen i @ !! ax_gen r fgxm_certRows))))
		(theorem F fgxm_capped () #"fg_capped fgxm_one fgxm_rows"
			(mm1-proof
				(tac-bind
					(tac-bind (fgxm-cases%m 9 (mm1-efn fgxm-capAt))
						(lambda (%u17)
							(tac-return
								`(!! ax_gen i @ !! ax_gen r @ Lmpd (Lsyl anl (seq_bound fgxm_seqD)) ,%u17))))
					(lambda (%v18) (fresh %v18)))))
		(theorem F fgxm_okMain () #"ws_funcOk fgxm_fs fgxm_f0"
			'(ws_funcOkI (ws_typedI ws_xSig1 ws_xSig1 ws_xTys0 fgxm_seqD fgxm_cert fgxm_n7 ws_fstPr)))
		(theorem F fgxm_okHelp () #"ws_funcOk fgxm_fs fgxm_f1"
			'(ws_funcOkI (ws_typedI ws_xSig1 ws_xSig1 ws_xTys0 fgxm_seqD fgxm_cert fgxm_n9 ws_fstPr)))
		(theorem F fgxm_seqFs () #"seq_of fgxm_fs fgxm_two seq_univ"
			(mm1-proof (fgxm-seq 'fgxm_fs)))
		(theorem F fgxm_fCases ((i f set)) #"bytes_at (ws_funcs fgxm_mod) i f -> f = fgxm_f0 \/ f = fgxm_f1"
			(let* ((at '(mpbid (La1i (seq_edgeCong ws_getFuncs)) Lid)))
				(let*
					((cas
							(lambda (k)
								(list 'exp (list 'Lsyl (if (= k 0) 'orl 'orr) (list 'Lmpd 'anr (list 'Lmpd (list 'anwl at) (list 'La1i (list 'ax_mp 'fgxm_seqFs (list 'ax_mp (if (= k 0) 'fgxm_nMain 'fgxm_nHelp) 'ws_nthAt))))))))))
					(list 'Lmpd (list 'Lsyl 'anl (list 'Lsyl '(seq_bound fgxm_seqFs) at)) (fgxm-cases 1 cas)))))
		(theorem F pub fgxm_valid () #"ws_valid fgxm_mod"
			(mm1-proof
				(tac-bind
					(tac-bind (fgxm-set 'fgxm_f0)
						(lambda (%u19)
							(tac-return
								`(iani (iani (iani (iani (mtbir (Teqeq1 ws_getFuncs) (ws_consNe ,%u19)) (mpbir (ws_leCong ws_getPages mEqId) ws_xLe)) (ws_bytesEx ws_getData bytes_emptySeq)) (ws_seqEx (mpbir (seq_ofCong ws_getFuncs) fgxm_seqFs))) (!! ax_gen i @ !! ax_gen f @ Lsyl (eori (mpbird (Lsyl ws_funcOkEq (iand (La1i ws_getFuncs) Lid)) (La1i fgxm_okMain)) (mpbird (Lsyl ws_funcOkEq (iand (La1i ws_getFuncs) Lid)) (La1i fgxm_okHelp))) fgxm_fCases)))))
					(lambda (%v20) (fresh %v20)))))
		(define (fgxm-der n)
			(mm1-lazy
				(fresh
					`(ax_mp
						(iani (iani fgxm_cert fgxm_capped)
							(ax_mp ,n
								(eximi (eximi (iand (Lsyl anr anl) (mEqTrd (Lsyl ws_fstEq anr) (La1i ws_fstPr)))))))
						(fgl_fEx1 (La1i (ws_seqSet fgxm_seqD)) (mpbird (Lsyl fgx_derB anr) anl))))))
		(theorem F fgxm_derMain ()
			#"fg_der fgxm_fs ws_xL ws_xI32 fgxm_one (ws_jdg ws_xG0 fgxm_body bytes_empty ws_xI32 fgxm_two)"
			(mm1-proof (fgxm-der 'fgxm_n7)))
		(theorem F fgxm_derHelp ()
			#"fg_der fgxm_fs ws_xL ws_xI32 fgxm_one (ws_jdg ws_xG0 fgxm_helper bytes_empty ws_xI32 fgxm_one)"
			(mm1-proof (fgxm-der 'fgxm_n9)))
		(theorem F pub fgxm_deep () #"fg_deep fgxm_mod (ms mz)"
			(mm1-proof
				(let*
					((one
							(lambda (proof)
								(list 'mpbird (list 'bitrd (irt-app 'fgl_fDerCong '(mEqTrd fgx_ltC (La1i (ws_appEq ws_getParams ws_getLocals))) '(mEqTrd fgk_resEq (La1i ws_getResults)) '(mEqTrd fgx_jC (La1i (ws_jdgEq (seq_consCongX ws_getResults) ws_getBody mEqId ws_getResults ws_getPeak)))) '(La1i (fgx_derF ws_getFuncs))) (list 'La1i proof)))))
					(fresh
						`(!! ax_gen i
							(!! ax_gen f (Lsyl (eori ,(one 'fgxm_derMain) ,(one 'fgxm_derHelp)) fgxm_fCases)))))))))
