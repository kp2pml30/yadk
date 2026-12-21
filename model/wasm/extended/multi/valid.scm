# Transpiled once from R2.2-zf.2a/multi/valid.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended multi valid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended multi trace) F) model/wasm/extended/multi/trace:)
		(prefix (only (model wasm extended validation validation) F) model/wasm/extended/validation/validation:)
		(only (model wasm core cong) ws-unfold)
		(only (model wasm extended multi trace) ws-mvseq ws-mvset))
	(export F ws-mvck ws-mvclt ws-mvcnth ws-mvcname ws-mvcdbl ws-mvccases)
	(begin
		(define F (unit "model/wasm/extended/multi/valid"))
		(import-unit F model/wasm/extended/multi/trace:F)
		(import-unit F model/wasm/extended/validation/validation:F)
		(define (ws-mvck k) (if (= k 0) 'pZeroNat (list 'pSuccNat (ws-mvck (- k 1)))))
		(define (ws-mvclt a b)
			(if (= b (+ a 1)) (list 'ordLtSuccSelf (ws-mvck a))
				(list 'ordTrans (ws-mvck a) (ws-mvclt a (- b 1)) (list 'ordLtSuccSelf (ws-mvck (- b 1))))))
		(define (ws-mvcnth e k)
			(mm1-lazy
				(let ((%m7 e))
					(cond
						((and (pair? %m7) (equal? (car %m7) 'seq_cons) (pair? (cdr %m7))
								(pair? (cdr (cdr %m7))) (null? (cdr (cdr (cdr %m7)))))
							(let* ((x (car (cdr %m7))) (s (car (cdr (cdr %m7)))))
								(if (= k 0) (tac-bind (ws-mvset x) (lambda (%v10) (tac-bind (let ((%m8 s)) (cond ((and (pair? %m8) (equal? (car %m8) 'bytes_empty) (null? (cdr %m8))) (tac-return '(! seq_emptySeq seq_univ))) (#true (ws-mvseq s)) (else (mm1-error "match: no arm matches" %m8)))) (lambda (%v11) (tac-return (list 'ws_nthCons0 %v10 %v11)))))) (tac-bind (ws-mvseq s) (lambda (%v12) (tac-bind (ws-mvcnth s (- k 1)) (lambda (%v13) (tac-return (list 'ws_nthConsS %v12 %v13)))))))))
						(#true (tac-bind (ws-unfold e) (lambda (%v14) (ws-mvcnth %v14 k))))
						(else (mm1-error "match: no arm matches" %m7))))))
		(define (ws-mvcname s k) (string->symbol (string-append s (mm1-string k))))
		(define (ws-mvcdbl n p ts) (if (null? ts) p (ws-mvcdbl n (list 'ws_ltDbl n (car ts) p) (cdr ts))))
		(define (ws-mvccases seqd nth ok k)
			(if (< k 0) '(La1i (absurd bytes_noZeroIndex))
				(list 'ws_caseStep (ws-mvck k) (list 'ws_rowOkAt seqd (ws-mvcname nth k) (ws-mvcname ok k))
					(ws-mvccases seqd nth ok (- k 1)))))
		# Typing certificates of `ws_mvF` and `ws_mvG`: function table, stack-order results `[i64, i32]`, label contexts
		(def F ws_mvcFs () class #"seq_cons ws_mvF (seq_cons ws_mvG bytes_empty)")
		(def F ws_mvcR () class #"seq_cons (ms mz) (seq_cons mz bytes_empty)")
		(def F ws_mvcI32 () class #"seq_cons mz bytes_empty")
		(def F ws_mvcI64 () class #"seq_cons (ms mz) bytes_empty")
		(def F ws_mvcTwo () class #"ms (ms mz)")
		(def F ws_mvcG0 () class #"seq_cons ws_mvcR bytes_empty")
		(def F ws_mvcG1 () class #"seq_cons ws_mvcR ws_mvcG0")
		(def F ws_mvcCall () class #"ws_cons (ws_inst ws_tCall (ms mz)) mz")
		(def F ws_mvcNone () class #"ws_aux mz mz mz bytes_empty mz mz mz mz mz mz")
		# f: function end, `call 1`, `local.get 1`, `local.get 0` (the body)
		(def F ws_mvcF0 () class #"ws_pr (ws_jdg ws_mvcG0 mz mz ws_mvcR ws_mvcR ws_mvcTwo) ws_mvcNone")
		(def F ws_mvcF1 () class
			#"ws_pr (ws_jdg ws_mvcG0 ws_mvcCall mz ws_mvcR ws_mvcR ws_mvcTwo) (ws_aux ws_tCall (ms mz) mz bytes_empty ws_mvcR ws_mvcR ws_mvcTwo mz mz ws_mvG)")
		(def F ws_mvcF2 () class
			#"ws_pr (ws_jdg ws_mvcG0 (ws_cons ws_mvGet1 ws_mvcCall) mz ws_mvcI32 ws_mvcR ws_mvcTwo) (ws_aux ws_tGet (ms mz) ws_mvcCall ws_mvcI32 bytes_empty ws_mvcI64 ws_mvcTwo mz mz (ms mz))")
		(def F ws_mvcF3 () class
			#"ws_pr (ws_jdg ws_mvcG0 ws_mvFBody mz bytes_empty ws_mvcR ws_mvcTwo) (ws_aux ws_tGet mz (ws_cons ws_mvGet1 ws_mvcCall) bytes_empty bytes_empty ws_mvcI32 ws_mvcTwo mz mz mz)")
		(def F ws_mvcDF () class
			#"seq_cons ws_mvcF0 (seq_cons ws_mvcF1 (seq_cons ws_mvcF2 (seq_cons ws_mvcF3 bytes_empty)))")
		# g: function end, arm end, then arm, else arm, the `if`, `local.get 0` (the body)
		(def F ws_mvcG0r () class #"ws_pr (ws_jdg ws_mvcG0 mz mz ws_mvcR ws_mvcR ws_mvcTwo) ws_mvcNone")
		(def F ws_mvcG1r () class #"ws_pr (ws_jdg ws_mvcG1 mz mz ws_mvcR ws_mvcR ws_mvcTwo) ws_mvcNone")
		(def F ws_mvcG2r () class
			#"ws_pr (ws_jdg ws_mvcG1 (ws_cons ws_mvGet1 mz) mz ws_mvcI32 ws_mvcR ws_mvcTwo) (ws_aux ws_tGet (ms mz) mz ws_mvcI32 bytes_empty ws_mvcI64 ws_mvcTwo mz mz (ms mz))")
		(def F ws_mvcG3r () class
			#"ws_pr (ws_jdg ws_mvcG1 ws_mvYes mz bytes_empty ws_mvcR ws_mvcTwo) (ws_aux ws_tGet mz (ws_cons ws_mvGet1 mz) bytes_empty bytes_empty ws_mvcI32 ws_mvcTwo mz mz mz)")
		(def F ws_mvcG4r () class
			#"ws_pr (ws_jdg ws_mvcG1 (ws_cons (ws_inst ws_tC64 mz) mz) mz ws_mvcI32 ws_mvcR ws_mvcTwo) (ws_aux ws_tC64 mz mz ws_mvcI32 bytes_empty ws_mvcI64 ws_mvcTwo mz mz mz)")
		(def F ws_mvcG5r () class
			#"ws_pr (ws_jdg ws_mvcG1 ws_mvNo mz bytes_empty ws_mvcR ws_mvcTwo) (ws_aux ws_tC32 mz (ws_cons (ws_inst ws_tC64 mz) mz) bytes_empty bytes_empty ws_mvcI32 ws_mvcTwo mz mz mz)")
		(def F ws_mvcG6r () class
			#"ws_pr (ws_jdg ws_mvcG0 (ws_cons ws_mvIf mz) mz ws_mvcI32 ws_mvcR ws_mvcTwo) (ws_aux ws_tIf (ws_pr (ws_pr bytes_empty ws_mPair) (ws_pr ws_mvYes ws_mvNo)) mz bytes_empty bytes_empty ws_mPair ws_mvcTwo ws_mvcTwo ws_mvcTwo (ws_pr ws_mvYes ws_mvNo))")
		(def F ws_mvcG7r () class
			#"ws_pr (ws_jdg ws_mvcG0 ws_mvGBody mz bytes_empty ws_mvcR ws_mvcTwo) (ws_aux ws_tGet mz (ws_cons ws_mvIf mz) bytes_empty bytes_empty ws_mvcI32 ws_mvcTwo mz mz mz)")
		(def F ws_mvcDG () class
			#"seq_cons ws_mvcG0r (seq_cons ws_mvcG1r (seq_cons ws_mvcG2r (seq_cons ws_mvcG3r (seq_cons ws_mvcG4r (seq_cons ws_mvcG5r (seq_cons ws_mvcG6r (seq_cons ws_mvcG7r bytes_empty)))))))")
		# Type lists
		(theorem F ws_mvcSeqE () #"seq_of bytes_empty mz ws_types"
			'(! seq_emptySeq ws_types))
		(theorem F ws_mvcSeqI32 () #"seq_of ws_mvcI32 (ms mz) ws_types"
			'(ws_consSeq ws_tyI32 ws_mvcSeqE))
		(theorem F ws_mvcSeqI64 () #"seq_of ws_mvcI64 (ms mz) ws_types"
			'(ws_consSeq ws_tyI64 ws_mvcSeqE))
		(theorem F ws_mvcSeqR () #"seq_of ws_mvcR ws_mvcTwo ws_types"
			'(ws_consSeq ws_tyI64 ws_mvcSeqI32))
		(theorem F ws_mvcSeqP () #"seq_of ws_mPair ws_mvcTwo ws_types"
			'(ws_consSeq ws_tyI32 ws_mvcSeqI64))
		(theorem F ws_mvcTysE () #"ws_tys bytes_empty"
			'(!! ws_seqEx aux1 ws_mvcSeqE))
		(theorem F ws_mvcTysI32 () #"ws_tys ws_mvcI32"
			'(!! ws_seqEx aux1 ws_mvcSeqI32))
		(theorem F ws_mvcTysR () #"ws_tys ws_mvcR"
			'(!! ws_seqEx aux1 ws_mvcSeqR))
		(theorem F ws_mvcTysP () #"ws_tys ws_mPair"
			'(!! ws_seqEx aux1 ws_mvcSeqP))
		(theorem F ws_mvcRev () #"ws_rev ws_mPair = ws_mvcR"
			'(ws_revTwo (ws_natSet pZeroNat) (ws_natSet (pSuccNat pZeroNat))))
		(theorem F ws_mvcAppR () #"ws_app ws_mvcR bytes_empty = ws_mvcR"
			'(ws_appEmptyR ws_mvcSeqR))
		(theorem F ws_mvcAppI32 () #"ws_app ws_mvcI32 bytes_empty = ws_mvcI32"
			'(ws_appEmptyR ws_mvcSeqI32))
		(theorem F ws_mvcAppP () #"ws_app ws_mPair bytes_empty = ws_mPair"
			'(ws_appEmptyR ws_mvcSeqP))
		# `[i64] ++ [i32]` is the result stack
		(theorem F ws_mvcAppTop () #"ws_app ws_mvcI64 ws_mvcI32 = ws_mvcR"
			'(ws_appSingle (ws_natSet (pSuccNat pZeroNat))))
		# Locals `(i32 i64)`
		(theorem F ws_mvcLoc0 () #"ws_nth ws_mPair mz mz"
			(mm1-proof (ws-mvcnth '(ws_mPair) 0)))
		(theorem F ws_mvcLoc1 () #"ws_nth ws_mPair (ms mz) (ms mz)"
			(mm1-proof (ws-mvcnth '(ws_mPair) 1)))
		(theorem F ws_mvcFnG () #"ws_nth ws_mvcFs (ms mz) ws_mvG"
			'(ws_nthConsS ws_mvGSeq (ws_nthCons0 ws_mvGSet (! seq_emptySeq seq_univ))))
		# Peaks: every row is 2; the stacks below are 0, 1, 2 high
		(theorem F ws_mvcTwoNat () #"pNat ws_mvcTwo"
			'(pSuccNat (pSuccNat pZeroNat)))
		(theorem F ws_mvcPkR () #"ws_mvcTwo = ws_height mz (ws_len ws_mvcR)"
			'(Teqcom @ mEqTr ws_heightLive (ws_lenOf ws_mvcSeqR)))
		(theorem F ws_mvcPk2 () #"ws_mvcTwo = ws_max (ws_height mz (ws_len ws_mvcR)) ws_mvcTwo"
			'(Teqcom @ mEqTr (ws_maxEq (mEqTr ws_heightLive (ws_lenOf ws_mvcSeqR)) mEqId)
				(ws_maxSame ws_mvcTwoNat)))
		(theorem F ws_mvcPk1 () #"ws_mvcTwo = ws_max (ws_height mz (ws_len ws_mvcI32)) ws_mvcTwo"
			`(Teqcom @ mEqTr (ws_maxEq (mEqTr ws_heightLive (ws_lenOf ws_mvcSeqI32)) mEqId)
				(ws_maxR ,(ws-mvclt 1 2))))
		(theorem F ws_mvcPk0 () #"ws_mvcTwo = ws_max (ws_height mz (ws_len bytes_empty)) ws_mvcTwo"
			`(Teqcom @ mEqTr (ws_maxEq (mEqTr ws_heightLive ws_lenEmpty) mEqId) (ws_maxR ,(ws-mvclt 0 2))))
		# The `if`: `max 1 (0 + max 2 2)` below, 2 after
		(theorem F ws_mvcPkIf ()
			#"ws_mvcTwo = ws_max (ws_height mz (ws_max (ws_len ws_mvcI32) (pAdd (ws_len bytes_empty) (ws_max ws_mvcTwo ws_mvcTwo)))) ws_mvcTwo"
			`(Teqcom @ mEqTr
				(ws_maxEq
					(mEqTr ws_heightLive @ mEqTr
						(ws_maxEq (ws_lenOf ws_mvcSeqI32)
							(mEqTr (pAddEq ws_lenEmpty (ws_maxSame ws_mvcTwoNat)) (Tadd01 ws_mvcTwoNat)))
						(ws_maxR ,(ws-mvclt 1 2))) mEqId) (ws_maxSame ws_mvcTwoNat)))
		(theorem F ws_mvcLe () #"ws_le (ms mz) u10000"
			(list 'ordTrans (ws-mvck 1)
				(ws-mvcdbl (ws-mvck 1) 'word_bound1w1
					'(tu2 tu4 tu8 tu10 tu20 tu40 tu80 tu100 tu200 tu400 tu800 tu1000 tu2000 tu4000 tu8000))
				'(ordLtSuccSelf tu10000)))
		(theorem F ws_mvcSeqDF () #"seq_of ws_mvcDF (ms (ms (ms (ms mz)))) seq_univ"
			(mm1-proof (ws-mvseq '(ws_mvcDF))))
		(theorem F ws_mvcNthF0 () #"ws_nth ws_mvcDF mz ws_mvcF0"
			(mm1-proof (ws-mvcnth '(ws_mvcDF) 0)))
		(theorem F ws_mvcNthF1 () #"ws_nth ws_mvcDF (ms mz) ws_mvcF1"
			(mm1-proof (ws-mvcnth '(ws_mvcDF) 1)))
		(theorem F ws_mvcNthF2 () #"ws_nth ws_mvcDF (ms (ms mz)) ws_mvcF2"
			(mm1-proof (ws-mvcnth '(ws_mvcDF) 2)))
		(theorem F ws_mvcNthF3 () #"ws_nth ws_mvcDF (ms (ms (ms mz))) ws_mvcF3"
			(mm1-proof (ws-mvcnth '(ws_mvcDF) 3)))
		# f's end: the results
		(theorem F ws_mvcOkF0 () #"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDF mz ws_mvcF0"
			'(ws_rowOkI @ ws_ruleEndI ws_mvcTysR ws_mvcTysR ws_mvcTysE (ws_popdAll ws_mvcSeqR) ws_mvcPkR))
		# `call 1` pops and pushes `[i64, i32]`
		(theorem F ws_mvcOkF1 () #"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDF (ms mz) ws_mvcF1"
			`(ws_rowOkI @ ws_ruleSimpleI ws_mvcTysR ws_mvcTysR ws_mvcTysE
				(mpbi
					(ws_effectCong mEqId mEqId mEqId mEqId mEqId (mEqTr (ws_revEq ws_getParams) ws_mvcRev)
						(mEqTr (ws_revEq ws_getResults) ws_mvcRev) mEqId) (ws_effCallI ws_mvcFnG))
				(ws_popdAll ws_mvcSeqR)
				(ws_beforeI ws_mvcNthF0 ,(ws-mvclt 0 1)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId (Teqcom ws_mvcAppR) mEqId mEqId))) ws_mvcPk2))
		# `local.get 1` above the `i32`
		(theorem F ws_mvcOkF2 () #"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDF (ms (ms mz)) ws_mvcF2"
			`(ws_rowOkI @ ws_ruleSimpleI ws_mvcTysI32 ws_mvcTysR ws_mvcTysI32 (ws_effGetI ws_mvcLoc1)
				(ws_popdNone ws_mvcSeqI32)
				(ws_beforeI ws_mvcNthF1 ,(ws-mvclt 1 2)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId (Teqcom ws_mvcAppTop) mEqId mEqId))) ws_mvcPk1))
		# `local.get 0` on the empty stack
		(theorem F ws_mvcOkF3 () #"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDF (ms (ms (ms mz))) ws_mvcF3"
			`(ws_rowOkI @ ws_ruleSimpleI ws_mvcTysE ws_mvcTysR ws_mvcTysE (ws_effGetI ws_mvcLoc0)
				(ws_popdAll ws_mvcSeqE)
				(ws_beforeI ws_mvcNthF2 ,(ws-mvclt 2 3)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId (Teqcom ws_mvcAppI32) mEqId mEqId))) ws_mvcPk0))
		(theorem F ws_mvcRowsF ((i r set))
			#"bytes_at ws_mvcDF i r -> ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDF i r"
			`(Lmpd (Lsyl anl (seq_bound ws_mvcSeqDF)) ,(ws-mvccases 'ws_mvcSeqDF "ws_mvcNthF" "ws_mvcOkF" 3)))
		(theorem F ws_mvcCertF () #"ws_cert ws_mvcFs ws_mPair ws_mvcR ws_mvcDF"
			'(ian (!! ws_seqEx aux1 ws_mvcSeqDF) (!! ax_gen i @ !! ax_gen r ws_mvcRowsF)))
		(theorem F ws_mvcTypedF () #"ws_typed ws_mvcFs ws_mPair ws_mPair bytes_empty ws_mvFBody ws_mvcTwo"
			'(ws_typedI ws_mvcTysP ws_mvcTysP ws_mvcTysE ws_mvcAppP ws_mvcRev ws_mvcSeqDF ws_mvcCertF
				ws_mvcNthF3 ws_fstPr))
		(theorem F ws_mvcSeqDG () #"seq_of ws_mvcDG (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))) seq_univ"
			(mm1-proof (ws-mvseq '(ws_mvcDG))))
		(theorem F ws_mvcNthG0 () #"ws_nth ws_mvcDG mz ws_mvcG0r"
			(mm1-proof (ws-mvcnth '(ws_mvcDG) 0)))
		(theorem F ws_mvcNthG1 () #"ws_nth ws_mvcDG (ms mz) ws_mvcG1r"
			(mm1-proof (ws-mvcnth '(ws_mvcDG) 1)))
		(theorem F ws_mvcNthG2 () #"ws_nth ws_mvcDG (ms (ms mz)) ws_mvcG2r"
			(mm1-proof (ws-mvcnth '(ws_mvcDG) 2)))
		(theorem F ws_mvcNthG3 () #"ws_nth ws_mvcDG (ms (ms (ms mz))) ws_mvcG3r"
			(mm1-proof (ws-mvcnth '(ws_mvcDG) 3)))
		(theorem F ws_mvcNthG4 () #"ws_nth ws_mvcDG (ms (ms (ms (ms mz)))) ws_mvcG4r"
			(mm1-proof (ws-mvcnth '(ws_mvcDG) 4)))
		(theorem F ws_mvcNthG5 () #"ws_nth ws_mvcDG (ms (ms (ms (ms (ms mz))))) ws_mvcG5r"
			(mm1-proof (ws-mvcnth '(ws_mvcDG) 5)))
		(theorem F ws_mvcNthG6 () #"ws_nth ws_mvcDG (ms (ms (ms (ms (ms (ms mz)))))) ws_mvcG6r"
			(mm1-proof (ws-mvcnth '(ws_mvcDG) 6)))
		(theorem F ws_mvcNthG7 () #"ws_nth ws_mvcDG (ms (ms (ms (ms (ms (ms (ms mz))))))) ws_mvcG7r"
			(mm1-proof (ws-mvcnth '(ws_mvcDG) 7)))
		# g's end and the arms' end: the results
		(theorem F ws_mvcOkG0 () #"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDG mz ws_mvcG0r"
			'(ws_rowOkI @ ws_ruleEndI ws_mvcTysR ws_mvcTysR ws_mvcTysE (ws_popdAll ws_mvcSeqR) ws_mvcPkR))
		(theorem F ws_mvcOkG1 () #"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDG (ms mz) ws_mvcG1r"
			'(ws_rowOkI @ ws_ruleEndI ws_mvcTysR ws_mvcTysR ws_mvcTysE (ws_popdAll ws_mvcSeqR) ws_mvcPkR))
		# Then arm: `local.get 0; local.get 1`
		(theorem F ws_mvcOkG2 () #"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDG (ms (ms mz)) ws_mvcG2r"
			`(ws_rowOkI @ ws_ruleSimpleI ws_mvcTysI32 ws_mvcTysR ws_mvcTysI32 (ws_effGetI ws_mvcLoc1)
				(ws_popdNone ws_mvcSeqI32)
				(ws_beforeI ws_mvcNthG1 ,(ws-mvclt 1 2)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId (Teqcom ws_mvcAppTop) mEqId mEqId))) ws_mvcPk1))
		(theorem F ws_mvcOkG3 () #"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDG (ms (ms (ms mz))) ws_mvcG3r"
			`(ws_rowOkI @ ws_ruleSimpleI ws_mvcTysE ws_mvcTysR ws_mvcTysE (ws_effGetI ws_mvcLoc0)
				(ws_popdAll ws_mvcSeqE)
				(ws_beforeI ws_mvcNthG2 ,(ws-mvclt 2 3)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId (Teqcom ws_mvcAppI32) mEqId mEqId))) ws_mvcPk0))
		# Else arm: `i32.const 0; i64.const 0`
		(theorem F ws_mvcOkG4 ()
			#"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDG (ms (ms (ms (ms mz)))) ws_mvcG4r"
			`(ws_rowOkI @ ws_ruleSimpleI ws_mvcTysI32 ws_mvcTysR ws_mvcTysI32
				(ws_effC64I (iani pZeroNat wasm_zeroLt64)) (ws_popdNone ws_mvcSeqI32)
				(ws_beforeI ws_mvcNthG1 ,(ws-mvclt 1 4)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId (Teqcom ws_mvcAppTop) mEqId mEqId))) ws_mvcPk1))
		(theorem F ws_mvcOkG5 ()
			#"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDG (ms (ms (ms (ms (ms mz))))) ws_mvcG5r"
			`(ws_rowOkI @ ws_ruleSimpleI ws_mvcTysE ws_mvcTysR ws_mvcTysE
				(ws_effC32I (iani pZeroNat wasm_zeroLt32)) (ws_popdAll ws_mvcSeqE)
				(ws_beforeI ws_mvcNthG4 ,(ws-mvclt 4 5)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId (Teqcom ws_mvcAppI32) mEqId mEqId))) ws_mvcPk0))
		# The `if (result i32 i64)` pops the condition; its arms at rows 3 and 5, the function end at row 0
		(theorem F ws_mvcOkG6 ()
			#"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDG (ms (ms (ms (ms (ms (ms mz)))))) ws_mvcG6r"
			`(ws_rowOkI @ ws_ruleIfI ws_mvcTysI32 ws_mvcTysR ws_mvcTysE ws_mvcTysE ws_mvcTysP
				(ws_popdI @ Teqcom @ mEqTr (ws_appEq (seq_consCong ws_revEmpty) mEqId) ws_mvcAppI32)
				(ws_beforeI ws_mvcNthG3 ,(ws-mvclt 3 6)
					(mEqTr ws_fstPr
						(ws_jdgEq (seq_consCongX (Teqcom ws_mvcRev)) mEqId mEqId (Teqcom ws_revEmpty)
							(Teqcom ws_mvcRev) mEqId)))
				(ws_beforeI ws_mvcNthG5 ,(ws-mvclt 5 6)
					(mEqTr ws_fstPr
						(ws_jdgEq (seq_consCongX (Teqcom ws_mvcRev)) mEqId mEqId (Teqcom ws_revEmpty)
							(Teqcom ws_mvcRev) mEqId)))
				(ws_beforeI ws_mvcNthG0 ,(ws-mvclt 0 6)
					(mEqTr ws_fstPr
						(ws_jdgEq mEqId mEqId mEqId (Teqcom @ mEqTr (ws_appEq ws_mvcRev mEqId) ws_mvcAppR)
							mEqId mEqId))) ws_mvcPkIf))
		# The condition `local.get 0`
		(theorem F ws_mvcOkG7 ()
			#"ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDG (ms (ms (ms (ms (ms (ms (ms mz))))))) ws_mvcG7r"
			`(ws_rowOkI @ ws_ruleSimpleI ws_mvcTysE ws_mvcTysR ws_mvcTysE (ws_effGetI ws_mvcLoc0)
				(ws_popdAll ws_mvcSeqE)
				(ws_beforeI ws_mvcNthG6 ,(ws-mvclt 6 7)
					(mEqTr ws_fstPr (ws_jdgEq mEqId mEqId mEqId (Teqcom ws_mvcAppI32) mEqId mEqId))) ws_mvcPk0))
		(theorem F ws_mvcRowsG ((i r set))
			#"bytes_at ws_mvcDG i r -> ws_rowOk ws_mvcFs ws_mPair ws_mvcR ws_mvcDG i r"
			`(Lmpd (Lsyl anl (seq_bound ws_mvcSeqDG)) ,(ws-mvccases 'ws_mvcSeqDG "ws_mvcNthG" "ws_mvcOkG" 7)))
		(theorem F ws_mvcCertG () #"ws_cert ws_mvcFs ws_mPair ws_mvcR ws_mvcDG"
			'(ian (!! ws_seqEx aux1 ws_mvcSeqDG) (!! ax_gen i @ !! ax_gen r ws_mvcRowsG)))
		(theorem F ws_mvcTypedG () #"ws_typed ws_mvcFs ws_mPair ws_mPair bytes_empty ws_mvGBody ws_mvcTwo"
			'(ws_typedI ws_mvcTysP ws_mvcTysP ws_mvcTysE ws_mvcAppP ws_mvcRev ws_mvcSeqDG ws_mvcCertG
				ws_mvcNthG7 ws_fstPr))
		# Both functions check at their annotated peak 2
		(theorem F pub ws_mvValid () #"ws_valid ws_mvMod"
			'(ws_validTwo ws_mvFSet ws_mvGSet (ordLtSuccSelf (pSuccNat pZeroNat)) ws_mvcLe bytes_emptySeq
				(ws_funcOkI ws_mvcTypedF) (ws_funcOkI ws_mvcTypedG)))
		# Validity and the two observable runs `f(5, 9) = (5, 9)`, `f(0, 9) = (0, 0)`
		(theorem F pub ws_mvMilestone ()
			#"ws_valid ws_mvMod /\ ws_steps ws_mvMod ws_mvBudget ws_mvTwelve (ws_boot ws_mvMod (seq_cons ws_mvNine (seq_cons ws_mvFive bytes_empty))) (ws_ok (seq_cons ws_mvNine (seq_cons ws_mvFive bytes_empty)) ws_mvMem) /\ ws_steps ws_mvMod ws_mvBudget ws_mvTwelve (ws_boot ws_mvMod (seq_cons ws_mvNine (seq_cons mz bytes_empty))) (ws_ok (seq_cons mz (seq_cons mz bytes_empty)) ws_mvMem)"
			'(iani (iani ws_mvValid ws_mvTrueExample) ws_mvFalseExample))))
