# Transpiled once from R3.1.3/stage/R3.1.2/fg/xreB.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg xreB)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fg xreA) F) R3.1.3/stage/R3.1.2/fg/xreA:)
		(rename (only (R3.1.2 fg rules) xre-cc xre-cw) (xre-cc ws-cc) (xre-cw ws-cw))
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xlt ws-xname ws-xnk ws-xseq)
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-app))
	(export F fgx-gG fgx-gN fgx-capk fgx-rowk fgx-cases)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/xreB"))
		(import-unit F R3.1.3/stage/R3.1.2/fg/xreA:F)
		# The headline hypotheses for `f(1)`: label depth 1, 64-bit room under budget 8, a closed code set, typed argument
		(theorem F fgx_bnd () #"fg_bnd ws_xMod"
			'(ax_mp fex_kcSet (!! eximi s fex_closedS)))
		(theorem F fgx_fOne ((i f set)) #"bytes_at (ws_funcs ws_xMod) i f -> f = ws_xFunc"
			(mm1-proof
				(tac-bind (ws-xseq 'ws_xFs)
					(lambda (sq)
						(let ((at '(mpbid (La1i (ax_mp ws_getFuncs seq_edgeCong)) Lid)))
							(fresh
								(list 'mpbid (list 'Lsyl (list 'ax_mp '(! seq_emptySeq seq_univ) 'seq_consHead) (list 'sylc 'fgc_lt1 (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl (list 'seq_bound sq) at)))) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl (list 'seq_bound sq) at))))) at)))))))
		(define (fgx-gG k) (if (or (= k 0) (= k 1) (= k 2) (= k 7)) 'ws_xG0 'ws_xG1))
		(define (fgx-gN k) (if (or (= k 0) (= k 1) (= k 2) (= k 7)) 1 2))
		# Row `k` has a label context of length at most 2
		(define (fgx-capk k)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (ws-xseq (fgx-gG k)) (lambda (%v5) (tac-return (list 'ws_lenOf %v5))))
							(lambda (%v6)
								(tac-return (list 'mEqTr (list 'ws_lenEq '(mEqTr (ws_fstEq ws_fstPr) ws_fstPr)) %v6))))
						(lambda (%v7) (tac-return (list 'ws_leCong %v7 'mEqId))))
					(lambda (%v8) (tac-return (list 'mpbir %v8 (ws-xlt (fgx-gN k) 3)))))))
		(define (fgx-rowk k)
			(mm1-lazy
				(tac-bind
					(tac-bind (tac-bind (fgx-capk k) (lambda (%v12) (tac-return (list 'La1i %v12))))
						(lambda (%v13)
							(tac-return
								(list 'mpbird (list 'Lsyl 'fgx_capC (list 'Lmpd 'anr (list 'Lmpd 'anl (list 'La1i (list 'ax_mp 'ws_xSeqD (list 'ax_mp (ws-xname "ws_xNth" k) 'ws_nthAt)))))) %v13))))
					(lambda (%v14) (tac-return (list 'exp %v14))))))
		(define (fgx-cases k)
			(mm1-lazy
				(if (< k 0) (tac-return '(La1i (absurd bytes_noZeroIndex)))
					(tac-bind (fgx-rowk k)
						(lambda (%v17)
							(tac-bind (fgx-cases (- k 1))
								(lambda (%v18) (tac-return (list 'ws_caseStep (ws-xnk k) %v17 %v18)))))))))
		(theorem F fgx_capC ((A B X class))
			#"A = B -> (ws_le (ws_len (ws_fst (ws_fst A))) X <-> ws_le (ws_len (ws_fst (ws_fst B))) X)"
			(mm1-proof
				(tac-bind (ws-cw '(ws_le (ws_len (ws_fst (ws_fst A))) X) 'A) (lambda (%v19) (fresh %v19)))))
		(theorem F fgx_capped () #"fg_capped (ms mz) ws_xD"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (fgx-cases 7)
								(lambda (%v20) (tac-return (list 'Lmpd '(Lsyl anl (seq_bound ws_xSeqD)) %v20))))
							(lambda (%v21) (tac-return (list '!! 'ax_gen 'r %v21))))
						(lambda (%v22) (tac-return (list '!! 'ax_gen 'i %v22)))) (lambda (%v23) (fresh %v23)))))
		(theorem F fgx_cappedT ((D T T2 class)) #"T = T2 -> (fg_capped D T <-> fg_capped D T2)"
			(mm1-proof (tac-bind (ws-cw '(fg_capped D T) 'T) (lambda (%v24) (fresh %v24)))))
		(theorem F fgx_derB ((F L R D J T T2 class) (bound i r set))
			#"T = T2 -> (ws_cert F L R T /\ fg_capped D T /\ E. i E. r (bytes_at T i r /\ ws_fst r = J) <-> ws_cert F L R T2 /\ fg_capped D T2 /\ E. i E. r (bytes_at T2 i r /\ ws_fst r = J))"
			(fresh '(aneqd (aneqd ws_certCong fgx_cappedT) (!! exeqd i @ !! exeqd r @ aneq1d seq_edgeCong))))
		# The body judgment of `ws_xFunc`, derived with label depth 1
		(theorem F fgx_der ()
			#"fg_der ws_xFs ws_xL ws_xI32 (ms mz) (ws_jdg (seq_cons ws_xI32 bytes_empty) ws_xBody bytes_empty ws_xI32 (ms mz))"
			(fresh
				'(ax_mp
					(iani (iani ws_xCert fgx_capped)
						(ax_mp ws_xNth7
							(eximi @ eximi @ iand (Lsyl anr anl) (mEqTrd (Lsyl ws_fstEq anr) (La1i ws_fstPr)))))
					(fgl_fEx1 (La1i (ws_seqSet ws_xSeqD)) (mpbird (Lsyl fgx_derB anr) anl)))))
		(theorem F fgx_ltC ((A B class)) #"A = B -> fg_lt A = fg_lt B"
			(mm1-proof (tac-bind (ws-cc '(fg_lt A) 'A) (lambda (%v25) (fresh %v25)))))
		(theorem F fgx_jC ((A B class))
			#"A = B -> ws_jdg (seq_cons (ws_results A) bytes_empty) (ws_body A) bytes_empty (ws_results A) (ws_peak A) = ws_jdg (seq_cons (ws_results B) bytes_empty) (ws_body B) bytes_empty (ws_results B) (ws_peak B)"
			(mm1-proof
				(tac-bind
					(ws-cc
						'(ws_jdg (seq_cons (ws_results A) bytes_empty) (ws_body A) bytes_empty (ws_results A)
							(ws_peak A)) 'A) (lambda (%v26) (fresh %v26)))))
		(theorem F fgx_deep () #"fg_deep ws_xMod (ms mz)"
			(mm1-proof
				(let* ((e '(Lsyl fgx_fOne Lid)))
					(fresh
						(list '!! 'ax_gen 'i
							(list '!! 'ax_gen 'f
								(list 'mpbird (list 'bitrd (irt-app 'fgl_fDerCong (list 'mEqTrd (list 'Lsyl 'fgx_ltC e) '(La1i (ax_mp ws_getLocals (ax_mp ws_getParams ws_appEq)))) (list 'mEqTrd (list 'Lsyl 'fgk_resEq e) '(La1i ws_getResults)) (list 'mEqTrd (list 'Lsyl 'fgx_jC e) '(La1i (ax_mp ws_getPeak (ax_mp ws_getResults (ax_mp mEqId (ax_mp ws_getBody (ax_mp (ax_mp ws_getResults seq_consCongX) ws_jdgEq)))))))) '(La1i (ax_mp ws_getFuncs fgx_derF))) '(La1i fgx_der))))))))))
