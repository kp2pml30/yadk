# Transpiled once from R2.2-zf.2a/cycle/valid.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended cycle valid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended cycle trace) F) model/wasm/extended/cycle/trace:)
		(prefix (only (model wasm extended validation validation) F) model/wasm/extended/validation/validation:)
		(only (model wasm core cong) ws-unfold)
		(only (model wasm extended cycle program) ws-cy-seqp ws-cy-setp))
	(export F ws-cvnk ws-cvseq ws-cvnth ws-cvdbl ws-cvcases)
	(begin
		(define F (unit "model/wasm/extended/cycle/valid"))
		(import-unit F model/wasm/extended/cycle/trace:F)
		(import-unit F model/wasm/extended/validation/validation:F)
		(define (ws-cvnk k) (if (= k 0) 'pZeroNat (list 'pSuccNat (ws-cvnk (- k 1)))))
		(define (ws-cvseq s)
			(mm1-lazy
				(let ((%m1 s))
					(cond
						((and (pair? %m1) (equal? (car %m1) 'bytes_empty) (null? (cdr %m1)))
							(tac-return '(! seq_emptySeq seq_univ))) (#true (ws-cy-seqp s))
						(else (mm1-error "match: no arm matches" %m1))))))
		(define (ws-cvnth e k)
			(mm1-lazy
				(let ((%m8 e))
					(cond
						((and (pair? %m8) (equal? (car %m8) 'seq_cons) (pair? (cdr %m8))
								(pair? (cdr (cdr %m8))) (null? (cdr (cdr (cdr %m8)))))
							(let* ((x (car (cdr %m8))) (s (car (cdr (cdr %m8)))))
								(if (= k 0) (tac-bind (ws-cy-setp x) (lambda (%v10) (tac-bind (ws-cvseq s) (lambda (%v11) (tac-return (list 'ws_nthCons0 %v10 %v11)))))) (tac-bind (ws-cvseq s) (lambda (%v12) (tac-bind (ws-cvnth s (- k 1)) (lambda (%v13) (tac-return (list 'ws_nthConsS %v12 %v13)))))))))
						(#true (tac-bind (ws-unfold e) (lambda (%v14) (ws-cvnth %v14 k))))
						(else (mm1-error "match: no arm matches" %m8))))))
		(define (ws-cvdbl n p ts) (if (null? ts) p (ws-cvdbl n (list 'ws_ltDbl n (car ts) p) (cdr ts))))
		(define (ws-cvcases sq nths oks k)
			(if (< k 0) '(La1i (absurd bytes_noZeroIndex))
				(list 'ws_caseStep (ws-cvnk k) (list 'ws_rowOkAt sq (mm1-nth k nths) (mm1-nth k oks))
					(ws-cvcases sq nths oks (- k 1)))))
		# Typing certificates: under the function label `[]`, row 0 is the dead end, row 1 the `return_call`
		(def F ws_cvFs () class #"seq_cons ws_cyA (seq_cons ws_cyB bytes_empty)")
		(def F ws_cvG () class #"seq_cons bytes_empty bytes_empty")
		(def F ws_cvLA () class #"ws_app bytes_empty bytes_empty")
		(def F ws_cvLB () class #"ws_app bytes_empty (seq_cons mz bytes_empty)")
		(def F ws_cvE () class
			#"ws_pr (ws_jdg ws_cvG mz (ms mz) bytes_empty bytes_empty mz) (ws_aux mz mz mz bytes_empty mz mz mz mz mz mz)")
		(def F ws_cvRA () class
			#"ws_pr (ws_jdg ws_cvG ws_cyAcode mz bytes_empty bytes_empty mz) (ws_aux ws_tTail (ms mz) mz bytes_empty mz mz mz mz mz ws_cyB)")
		(def F ws_cvRB () class
			#"ws_pr (ws_jdg ws_cvG ws_cyBcode mz bytes_empty bytes_empty mz) (ws_aux ws_tTail mz mz bytes_empty mz mz mz mz mz ws_cyA)")
		(def F ws_cvDA () class #"seq_cons ws_cvE (seq_cons ws_cvRA bytes_empty)")
		(def F ws_cvDB () class #"seq_cons ws_cvE (seq_cons ws_cvRB bytes_empty)")
		(theorem F ws_cvSeqE () #"seq_of bytes_empty mz seq_univ"
			'(! seq_emptySeq seq_univ))
		(theorem F ws_cvTys0 () #"ws_tys bytes_empty"
			'(!! ws_seqEx aux1 (! seq_emptySeq ws_types)))
		(theorem F ws_cvTysI () #"ws_tys (seq_cons mz bytes_empty)"
			'(!! ws_seqEx aux1 (ws_consSeq ws_tyI32 (! seq_emptySeq ws_types))))
		(theorem F ws_cvLe () #"ws_le (ms mz) u10000"
			(list 'ordTrans (ws-cvnk 1)
				(ws-cvdbl (ws-cvnk 1) 'word_bound1w1
					'(tu2 tu4 tu8 tu10 tu20 tu40 tu80 tu100 tu200 tu400 tu800 tu1000 tu2000 tu4000 tu8000))
				'(ordLtSuccSelf tu10000)))
		# Peaks: dead `0`, live `max 0 0`
		(theorem F ws_cvPkD () #"mz = ws_height (ms mz) (ws_len bytes_empty)"
			'(Teqcom ws_heightDead))
		(theorem F ws_cvPkL () #"mz = ws_max (ws_height mz (ws_len bytes_empty)) mz"
			'(Teqcom @ mEqTr (ws_maxEq (mEqTr ws_heightLive ws_lenEmpty) mEqId) (ws_maxSame pZeroNat)))
		# Both callees take and return nothing
		(theorem F ws_cvNoParams ((Ps Rs Vs Body Pk class) (h #"Ps = bytes_empty"))
			#"bytes_empty = ws_app (ws_rev (ws_params (ws_func Ps Rs Vs Body Pk))) bytes_empty"
			'(Teqcom @ mEqTr (ws_appEq (mEqTr (ws_revEq (mEqTr ws_getParams h)) ws_revEmpty) mEqId)
				(ws_appEmptyL ws_cvSeqE)))
		(theorem F ws_cvNoResults ((Ps Rs Vs Body Pk class) (h #"Rs = bytes_empty"))
			#"ws_rev (ws_results (ws_func Ps Rs Vs Body Pk)) = bytes_empty"
			'(mEqTr (ws_revEq (mEqTr ws_getResults h)) ws_revEmpty))
		(theorem F ws_cvNthA () #"ws_nth ws_cvFs mz ws_cyA"
			(mm1-proof (ws-cvnth '(ws_cvFs) 0)))
		(theorem F ws_cvNthB () #"ws_nth ws_cvFs (ms mz) ws_cyB"
			(mm1-proof (ws-cvnth '(ws_cvFs) 1)))
		(theorem F ws_cvSeqDA () #"seq_of ws_cvDA (ms (ms mz)) seq_univ"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-cy-seqp '(ws_cvDA)) (lambda (%v15) (mm1-refine %v15)))
						mm1-refine-value))))
		(theorem F ws_cvSeqDB () #"seq_of ws_cvDB (ms (ms mz)) seq_univ"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (ws-cy-seqp '(ws_cvDB)) (lambda (%v16) (mm1-refine %v16)))
						mm1-refine-value))))
		(theorem F ws_cvNthA0 () #"ws_nth ws_cvDA mz ws_cvE"
			(mm1-proof (ws-cvnth '(ws_cvDA) 0)))
		(theorem F ws_cvNthA1 () #"ws_nth ws_cvDA (ms mz) ws_cvRA"
			(mm1-proof (ws-cvnth '(ws_cvDA) 1)))
		(theorem F ws_cvNthB0 () #"ws_nth ws_cvDB mz ws_cvE"
			(mm1-proof (ws-cvnth '(ws_cvDB) 0)))
		(theorem F ws_cvNthB1 () #"ws_nth ws_cvDB (ms mz) ws_cvRB"
			(mm1-proof (ws-cvnth '(ws_cvDB) 1)))
		# Dead end of `$a` after its `return_call`
		(theorem F ws_cvOkA0 () #"ws_rowOk ws_cvFs ws_cvLA bytes_empty ws_cvDA mz ws_cvE"
			'(ws_rowOkI @ ws_ruleEndI ws_cvTys0 ws_cvTys0 ws_cvTys0 (ws_popdAll ws_cvSeqE) ws_cvPkD))
		# `$a`: `return_call 1` on an empty stack; the rest is dead
		(theorem F ws_cvOkA1 () #"ws_rowOk ws_cvFs ws_cvLA bytes_empty ws_cvDA (ms mz) ws_cvRA"
			'(ws_rowOkI @ ws_ruleTailI ws_cvTys0 ws_cvTys0 ws_cvTys0 ws_cvNthB (ws_cvNoResults mEqId)
				(ws_popdI @ ws_cvNoParams mEqId) (ws_beforeI ws_cvNthA0 (ordLtSuccSelf pZeroNat) ws_fstPr)
				ws_cvPkL))
		# Dead end of `$b` after its `return_call`
		(theorem F ws_cvOkB0 () #"ws_rowOk ws_cvFs ws_cvLB bytes_empty ws_cvDB mz ws_cvE"
			'(ws_rowOkI @ ws_ruleEndI ws_cvTys0 ws_cvTys0 ws_cvTys0 (ws_popdAll ws_cvSeqE) ws_cvPkD))
		# `$b`: `return_call 0` on an empty stack; the rest is dead
		(theorem F ws_cvOkB1 () #"ws_rowOk ws_cvFs ws_cvLB bytes_empty ws_cvDB (ms mz) ws_cvRB"
			'(ws_rowOkI @ ws_ruleTailI ws_cvTys0 ws_cvTys0 ws_cvTys0 ws_cvNthA (ws_cvNoResults mEqId)
				(ws_popdI @ ws_cvNoParams mEqId) (ws_beforeI ws_cvNthB0 (ordLtSuccSelf pZeroNat) ws_fstPr)
				ws_cvPkL))
		(theorem F ws_cvRowsA ((i r set))
			#"bytes_at ws_cvDA i r -> ws_rowOk ws_cvFs ws_cvLA bytes_empty ws_cvDA i r"
			`(Lmpd (Lsyl anl (seq_bound ws_cvSeqDA))
				,(ws-cvcases 'ws_cvSeqDA '(ws_cvNthA0 ws_cvNthA1) '(ws_cvOkA0 ws_cvOkA1) 1)))
		(theorem F ws_cvRowsB ((i r set))
			#"bytes_at ws_cvDB i r -> ws_rowOk ws_cvFs ws_cvLB bytes_empty ws_cvDB i r"
			`(Lmpd (Lsyl anl (seq_bound ws_cvSeqDB))
				,(ws-cvcases 'ws_cvSeqDB '(ws_cvNthB0 ws_cvNthB1) '(ws_cvOkB0 ws_cvOkB1) 1)))
		(theorem F ws_cvCertA () #"ws_cert ws_cvFs ws_cvLA bytes_empty ws_cvDA"
			'(ian (!! ws_seqEx aux1 ws_cvSeqDA) (!! ax_gen i @ !! ax_gen r ws_cvRowsA)))
		(theorem F ws_cvCertB () #"ws_cert ws_cvFs ws_cvLB bytes_empty ws_cvDB"
			'(ian (!! ws_seqEx aux1 ws_cvSeqDB) (!! ax_gen i @ !! ax_gen r ws_cvRowsB)))
		(theorem F ws_cvTypedA () #"ws_typed ws_cvFs bytes_empty bytes_empty bytes_empty ws_cyAcode mz"
			'(ws_typedI ws_cvTys0 ws_cvTys0 ws_cvTys0 mEqId ws_revEmpty ws_cvSeqDA ws_cvCertA ws_cvNthA1
				ws_fstPr))
		(theorem F ws_cvTypedB ()
			#"ws_typed ws_cvFs bytes_empty bytes_empty (seq_cons mz bytes_empty) ws_cyBcode mz"
			'(ws_typedI ws_cvTys0 ws_cvTys0 ws_cvTysI mEqId ws_revEmpty ws_cvSeqDB ws_cvCertB ws_cvNthB1
				ws_fstPr))
		# The return_call cycle module validates: both bodies are typed with peak 0, one page of at most one
		(theorem F pub ws_cyValid () #"ws_valid ws_cyM"
			'(ws_validTwo ws_cyASet ws_cyBSet (ordLtSuccSelf (pSuccNat pZeroNat)) ws_cvLe bytes_emptySeq
				(ws_funcOkI ws_cvTypedA) (ws_funcOkI ws_cvTypedB)))
		# The module validates, traps at budget 2 on its first `return_call`, and at budget 3 runs `1 + 2 * k` edges
		# from boot back to `ws_cyAtA` for every natural `k`
		(theorem F pub ws_cyMilestone ((bound k set))
			#"ws_valid ws_cyM /\ ws_steps ws_cyM (ms (ms mz)) (ms (ms mz)) (ws_boot ws_cyM bytes_empty) (ws_budget ws_cyMem) /\ A. k (pNat k -> ws_steps ws_cyM (ms (ms (ms mz))) (pAdd (ms mz) (pMul (ms (ms mz)) k)) (ws_boot ws_cyM bytes_empty) ws_cyAtA)"
			'(ian (ian ws_cyValid ws_cyLow) (ax_gen ws_cyBootLaps)))))
