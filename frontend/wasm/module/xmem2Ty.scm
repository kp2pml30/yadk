# Transpiled once from R3.1.3/fg/xmem2Ty.mm1 at 53d8059; this is the source
(define-library (frontend wasm module xmem2Ty)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module xmem2Defs) F) frontend/wasm/module/xmem2Defs:)
		(prefix (only (frontend wasm module xmemTy) F) frontend/wasm/module/xmemTy:)
		(only (model wasm validation example) ws-xlt ws-xseq)
		(only (frontend wasm module xmemDefs) fgxm-seq fgxm-set)
		(only (frontend wasm module xmemTy) fgxm-cases fgxm-cases%m)
		(only (frontend wasm module xmemTyRows) fgxm-const fgxm-mem fgxm-nth fgxm-or)
		(only (model yair irTyping) irt-app))
	(export F fg2-n fg2-simple fg2-zeroW fg2-okRow fg2-rowAt fg2-capAt fg2-der)
	(begin
		(define F (unit "frontend/wasm/module/xmem2Ty"))
		(import-unit F frontend/wasm/module/xmem2Defs:F)
		(import-unit F frontend/wasm/module/xmemTy:F)
		(def F fg2_r3 () class
			#"fgxm_row fgxm_call ws_xI32 fgxm_one ws_tCall fgxm_one fgxm_load bytes_empty ws_xI32 fgxm_one fg2_help")
		(def F fg2_r5 () class
			#"fgxm_row fg2_ret bytes_empty fgxm_one ws_tC32 mz mz bytes_empty ws_xI32 fgxm_one mz")
		(def F fg2_r6 () class
			#"fgxm_row fg2_store fgxm_pairI fgxm_two ws_tStore ws_dtArg fg2_ret bytes_empty bytes_empty fgxm_one mz")
		(def F fg2_r7 () class
			#"fgxm_row fg2_val ws_xI32 fgxm_two ws_tC32 u1 fg2_store ws_xI32 fgxm_pairI fgxm_two mz")
		(def F fg2_r8 () class
			#"fgxm_row fg2_body bytes_empty fgxm_two ws_tC32 mz fg2_val bytes_empty ws_xI32 fgxm_two mz")
		(def F fg2_rows () class
			#"seq_cons fgxm_r0 (seq_cons fgxm_r1 (seq_cons fgxm_r2 (seq_cons fg2_r3 (seq_cons fgxm_r4 (seq_cons fg2_r5 (seq_cons fg2_r6 (seq_cons fg2_r7 (seq_cons fg2_r8 bytes_empty))))))))")
		(theorem F fg2_seqD () #"seq_of fg2_rows fgxm_nine seq_univ"
			(mm1-proof (fgxm-seq 'fg2_rows)))
		(define (fg2-n i) (mm1-lazy (fgxm-nth 'fg2_rows i)))
		(define (fg2-simple i j ta tk op p peak)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (fg2-n j)
							(lambda (%v4) (tac-return (list 'ws_beforeI %v4 (ws-xlt j i) 'ws_fstPr))))
						(lambda (%v5)
							(tac-return (list 'ws_ruleSimpleI ta 'ws_xTys1 tk (fgxm-or 16 op p) %v5 peak))))
					(lambda (%v6) (tac-return (list 'ws_rowOkI %v6))))))
		(define fg2-zeroW '(ian pZeroNat wasm_zeroLt32))
		(define (fg2-okRow i)
			(mm1-lazy
				(let ((%m9 i))
					(cond
						((mm1-equal? %m9 0)
							(tac-return
								'(ws_rowOkI (iani (iani (iani ws_xTys1 ws_xTys1) ws_xTys0) (orl (orl (orl (orl (orl (ian (ian mEqId mEqId) (Teqcom ws_xLenI)))))))))))
						((mm1-equal? %m9 1)
							(fg2-simple 1 0 'ws_xTys1 'ws_xTys0 14 (fgxm-mem 'fgxm_lastW) 'ws_xPkI))
						((mm1-equal? %m9 2)
							(fg2-simple 2 1 'ws_xTys1 'ws_xTys0 14 (fgxm-mem fg2-zeroW) 'ws_xPkI))
						((mm1-equal? %m9 3)
							(tac-bind
								(tac-bind (fgxm-nth 'fg2_fs 1) (lambda (%u11) (tac-return `(ian (ian (ian mEqId ,%u11) (mEqTr (Teqcom ws_xAppI) (ws_appEq (Teqcom ws_getParams) mEqId))) (mEqTr (Teqcom ws_xAppI) (ws_appEq (Teqcom ws_getResults) mEqId))))))
								(lambda (%v12) (fg2-simple 3 2 'ws_xTys1 'ws_xTys0 13 %v12 'ws_xPkI))))
						((mm1-equal? %m9 4)
							(fg2-simple 4 3 'ws_xTys0 'ws_xTys0 0 (fgxm-const 'fgxm_oneW) 'ws_xPkE))
						((mm1-equal? %m9 5)
							(fg2-simple 5 0 'ws_xTys0 'ws_xTys0 0 (fgxm-const fg2-zeroW) 'ws_xPkE))
						((mm1-equal? %m9 6)
							(fg2-simple 6 5 'fgxm_tys2 'ws_xTys0 15 (fgxm-mem fg2-zeroW) 'fgxm_pk21))
						((mm1-equal? %m9 7)
							(fg2-simple 7 6 'ws_xTys1 'ws_xTys1 0 (fgxm-const '(ian tu1 ws_u1Lt32)) 'fgxm_pk12))
						((mm1-equal? %m9 8)
							(fg2-simple 8 7 'ws_xTys0 'ws_xTys0 0 (fgxm-const fg2-zeroW) 'fgxm_pk02))
						(else (mm1-error "match: no arm matches" %m9))))))
		(define (fg2-rowAt k)
			(mm1-lazy
				(tac-bind (fg2-n k)
					(lambda (%v15)
						(tac-bind (fg2-okRow k)
							(lambda (%v16) (tac-return (list 'ws_rowOkAt 'fg2_seqD %v15 %v16))))))))
		(define (fg2-capAt k)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (fg2-n k) (lambda (%v31) (tac-return (list 'ax_mp %v31 'ws_nthAt)))) (lambda (%v32) (tac-return (list 'ax_mp 'fg2_seqD %v32)))) (lambda (%v33) (tac-return (list 'La1i %v33)))) (lambda (%v34) (tac-return (list 'Lmpd 'anl %v34))))
								(lambda (%v35) (tac-return (list 'Lmpd 'anr %v35))))
							(lambda (%v36) (tac-return (list 'Lsyl 'fgx_capC %v36))))
						(lambda (%v42)
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (ws-xseq 'ws_xG0) (lambda (%v37) (tac-return (list 'ws_lenOf %v37)))) (lambda (%v38) (tac-return (list 'mEqTr '(ws_lenEq (mEqTr (ws_fstEq ws_fstPr) ws_fstPr)) %v38)))) (lambda (%v39) (tac-return (list 'ws_leCong %v39 'mEqId)))) (lambda (%v40) (tac-return (list 'mpbir %v40 (ws-xlt 1 3))))) (lambda (%v41) (tac-return (list 'La1i %v41))))
								(lambda (%v43) (tac-return (list 'mpbird %v42 %v43))))))
					(lambda (%v44) (tac-return (list 'exp %v44))))))
		(theorem F fg2_certRows ((i r set))
			#"bytes_at fg2_rows i r -> ws_rowOk fg2_fs ws_xL ws_xI32 fg2_rows i r"
			(mm1-proof
				(tac-bind (fgxm-cases%m 8 (mm1-efn fg2-rowAt))
					(lambda (%u45) (tac-return `(Lmpd (Lsyl anl (seq_bound fg2_seqD)) ,%u45))))))
		(theorem F fg2_cert () #"ws_cert fg2_fs ws_xL ws_xI32 fg2_rows"
			'(ian (!! ws_seqEx aux1 fg2_seqD) (!! ax_gen i @ !! ax_gen r fg2_certRows)))
		(theorem F fg2_capped () #"fg_capped fgxm_one fg2_rows"
			(mm1-proof
				(tac-bind (fgxm-cases%m 8 (mm1-efn fg2-capAt))
					(lambda (%u46)
						(tac-return
							`(!! ax_gen i @ !! ax_gen r @ Lmpd (Lsyl anl (seq_bound fg2_seqD)) ,%u46))))))
		(theorem F fg2_okMain () #"ws_funcOk fg2_fs fg2_main"
			(mm1-proof
				(tac-bind (fg2-n 4)
					(lambda (%u48)
						(tac-return
							`(ws_funcOkI
								(ws_typedI ws_xSig1 ws_xSig1 ws_xTys0 fg2_seqD fg2_cert ,%u48 ws_fstPr)))))))
		(theorem F fg2_okHelp () #"ws_funcOk fg2_fs fg2_help"
			(mm1-proof
				(tac-bind (fg2-n 8)
					(lambda (%u49)
						(tac-return
							`(ws_funcOkI
								(ws_typedI ws_xSig1 ws_xSig1 ws_xTys0 fg2_seqD fg2_cert ,%u49 ws_fstPr)))))))
		(theorem F fg2_seqFs () #"seq_of fg2_fs fgxm_two seq_univ"
			(mm1-proof (fgxm-seq 'fg2_fs)))
		(theorem F fg2_fCases ((i f set)) #"bytes_at (ws_funcs fg2_mod) i f -> f = fg2_main \/ f = fg2_help"
			(mm1-proof
				(let* ((at '(mpbid (La1i (seq_edgeCong ws_getFuncs)) Lid)))
					(let*
						((cas
								(mm1-efn (lambda (k) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (fgxm-nth 'fg2_fs k) (lambda (%v50) (tac-return (list 'ax_mp %v50 'ws_nthAt)))) (lambda (%v51) (tac-return (list 'ax_mp 'fg2_seqFs %v51)))) (lambda (%v52) (tac-return (list 'La1i %v52)))) (lambda (%v53) (tac-return (list 'Lmpd (list 'anwl at) %v53)))) (lambda (%v54) (tac-return (list 'Lmpd 'anr %v54)))) (lambda (%v55) (tac-return (list 'Lsyl (if (= k 0) 'orl 'orr) %v55)))) (lambda (%v56) (tac-return (list 'exp %v56)))))))))
						(tac-bind (fgxm-cases%m 1 cas)
							(lambda (%v57)
								(tac-return (list 'Lmpd (list 'Lsyl 'anl (list 'Lsyl '(seq_bound fg2_seqFs) at)) %v57))))))))
		(theorem F pub fg2_valid () #"ws_valid fg2_mod"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind (fgxm-set 'fg2_main)
						(lambda (%u58)
							(tac-return
								`(iani (iani (iani (iani (mtbir (Teqeq1 ws_getFuncs) (ws_consNe ,%u58)) (mpbir (ws_leCong ws_getPages mEqId) ws_xLe)) (ws_bytesEx ws_getData bytes_emptySeq)) (ws_seqEx (mpbir (seq_ofCong ws_getFuncs) fg2_seqFs))) (!! ax_gen i @ !! ax_gen f @ Lsyl (eori (mpbird (Lsyl ws_funcOkEq (iand (La1i ws_getFuncs) Lid)) (La1i fg2_okMain)) (mpbird (Lsyl ws_funcOkEq (iand (La1i ws_getFuncs) Lid)) (La1i fg2_okHelp))) fg2_fCases))))))))
		(define (fg2-der k)
			(mm1-lazy
				(mm1-with-dummies (aux1 aux2 aux3)
					(tac-bind (fg2-n k)
						(lambda (%u62)
							(tac-return
								`(ax_mp (iani (iani fg2_cert fg2_capped) (ax_mp ,%u62 (eximi (eximi (iand (Lsyl anr anl) (mEqTrd (Lsyl ws_fstEq anr) (La1i ws_fstPr))))))) (fgl_fEx1 (La1i (ws_seqSet fg2_seqD)) (mpbird (Lsyl fgx_derB anr) anl)))))))))
		(theorem F fg2_derMain ()
			#"fg_der fg2_fs ws_xL ws_xI32 fgxm_one (ws_jdg ws_xG0 fgxm_addr bytes_empty ws_xI32 fgxm_one)"
			(mm1-proof (fg2-der 4)))
		(theorem F fg2_derHelp ()
			#"fg_der fg2_fs ws_xL ws_xI32 fgxm_one (ws_jdg ws_xG0 fg2_body bytes_empty ws_xI32 fgxm_two)"
			(mm1-proof (fg2-der 8)))
		(theorem F pub fg2_deep () #"fg_deep fg2_mod (ms mz)"
			(mm1-proof
				(let*
					((one
							(lambda (proof)
								(list 'mpbird (list 'bitrd (irt-app 'fgl_fDerCong '(mEqTrd fgx_ltC (La1i (ws_appEq ws_getParams ws_getLocals))) '(mEqTrd fgk_resEq (La1i ws_getResults)) '(mEqTrd fgx_jC (La1i (ws_jdgEq (seq_consCongX ws_getResults) ws_getBody mEqId ws_getResults ws_getPeak)))) '(La1i (fgx_derF ws_getFuncs))) (list 'La1i proof)))))
					(refine
						`(!! ax_gen i
							(!! ax_gen f (Lsyl (eori ,(one 'fg2_derMain) ,(one 'fg2_derHelp)) fg2_fCases)))))))))
