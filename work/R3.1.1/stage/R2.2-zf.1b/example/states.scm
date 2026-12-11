# Transpiled once from R3.1.1/stage/R2.2-zf.1b/example/states.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b example states)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b example program) F) R3.1.1/stage/R2.2-zf.1b/example/program:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-unfold))
	(export F ws-natp ws-seqp ws-setp)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/example/states"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/example/program:F)
		# Host argument `[1]`, operand stacks `[0]` and `[7]`, the zero-filled page
		(def F ws_xArgs () class #"seq_cons (ms mz) bytes_empty")
		(def F ws_xZero () class #"seq_cons mz bytes_empty")
		(def F ws_xSevenS () class #"seq_cons ws_n7 bytes_empty")
		(def F ws_xMem () class #"ws_image bytes_empty (ws_memSize ws_xMod)")
		# Every intermediate configuration of `f(1)` (R2.2-slice `example/states`); `ws_xStart` is state 0
		(def F ws_xStart () class
			#"ws_run (ws_cons (ws_inst ws_tCall mz) mz) ws_xArgs bytes_empty mz mz mz ws_xMem")
		(def F ws_xLabel () class #"ws_cons (ws_label mz mz ws_xArm bytes_empty ws_xTail) mz")
		(def F ws_xOuter () class #"ws_cons (ws_frame (ms mz) mz bytes_empty bytes_empty mz mz) mz")
		(def F ws_xInner () class
			#"ws_cons (ws_frame (ms mz) ws_xRet bytes_empty ws_xArgs mz ws_n4) ws_xOuter")
		(def F ws_x1 () class #"ws_run ws_xBody bytes_empty ws_xArgs mz ws_xOuter ws_n4 ws_xMem")
		(def F ws_x2 () class #"ws_run ws_xArm bytes_empty ws_xArgs ws_xLabel ws_xOuter ws_n4 ws_xMem")
		(def F ws_x3 () class #"ws_run ws_xCond ws_xArgs ws_xArgs ws_xLabel ws_xOuter ws_n4 ws_xMem")
		(def F ws_x4 () class
			#"ws_run (ws_cons (ws_inst ws_tBr mz) ws_xSeven) bytes_empty ws_xArgs ws_xLabel ws_xOuter ws_n4 ws_xMem")
		(def F ws_x5 () class #"ws_run ws_xTail bytes_empty ws_xArgs mz ws_xOuter ws_n4 ws_xMem")
		(def F ws_x6 () class #"ws_run ws_xCall ws_xZero ws_xArgs mz ws_xOuter ws_n4 ws_xMem")
		(def F ws_x7 () class #"ws_run ws_xBody bytes_empty ws_xZero mz ws_xInner ws_n8 ws_xMem")
		(def F ws_x8 () class #"ws_run ws_xArm bytes_empty ws_xZero ws_xLabel ws_xInner ws_n8 ws_xMem")
		(def F ws_x9 () class #"ws_run ws_xCond ws_xZero ws_xZero ws_xLabel ws_xInner ws_n8 ws_xMem")
		(def F ws_x10 () class #"ws_run ws_xSeven bytes_empty ws_xZero ws_xLabel ws_xInner ws_n8 ws_xMem")
		(def F ws_x11 () class #"ws_run ws_xRet ws_xSevenS ws_xZero ws_xLabel ws_xInner ws_n8 ws_xMem")
		(def F ws_x12 () class #"ws_run ws_xRet ws_xSevenS ws_xZero mz ws_xInner ws_n8 ws_xMem")
		(def F ws_x13 () class #"ws_run ws_xRet ws_xSevenS ws_xArgs mz ws_xOuter ws_n4 ws_xMem")
		(def F ws_x14 () class #"ws_run mz ws_xSevenS bytes_empty mz mz mz ws_xMem")
		(define (ws-natp e)
			(mm1-lazy
				(let ((%m3 e))
					(cond
						((and (mm1-pair? %m3) (mm1-equal? (car %m3) 'mz) (mm1-null? (cdr %m3)))
							(tac-return 'pZeroNat))
						((and (mm1-pair? %m3) (mm1-equal? (car %m3) 'ms) (mm1-pair? (cdr %m3))
								(mm1-null? (cdr (cdr %m3))))
							(let* ((a (car (cdr %m3))))
								(tac-bind (ws-natp a) (lambda (%v5) (tac-return (list 'pSuccNat %v5))))))
						(#true (tac-bind (ws-unfold e) (lambda (%v6) (ws-natp %v6))))
						(else (mm1-error "match: no arm matches" %m3))))))
		(define-values (ws-seqp ws-setp)
			(letrec
				((ws-seqp
						(lambda (e)
							(mm1-lazy
								(let ((%m11 e)) (cond ((and (mm1-pair? %m11) (mm1-equal? (car %m11) 'bytes_empty) (mm1-null? (cdr %m11))) (tac-return '(seq_emptySeq))) ((and (mm1-pair? %m11) (mm1-equal? (car %m11) 'seq_cons) (mm1-pair? (cdr %m11)) (mm1-pair? (cdr (cdr %m11))) (mm1-null? (cdr (cdr (cdr %m11))))) (let* ((x (car (cdr %m11))) (s (car (cdr (cdr %m11))))) (tac-bind (tac-bind (ws-setp x) (lambda (%v13) (tac-return (list 'ws_univ %v13)))) (lambda (%v14) (tac-bind (ws-seqp s) (lambda (%v15) (tac-return (list 'ws_consSeq %v14 %v15)))))))) (#true (tac-bind (ws-unfold e) (lambda (%v16) (ws-seqp %v16)))) (else (mm1-error "match: no arm matches" %m11)))))))
					(ws-setp
						(lambda (e)
							(mm1-lazy
								(let ((%m22 e)) (cond ((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'mz) (mm1-null? (cdr %m22))) (tac-return '(ws_natSet pZeroNat))) ((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'bytes_empty) (mm1-null? (cdr %m22))) (tac-return '(ws_natSet pZeroNat))) ((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'ms) (mm1-pair? (cdr %m22)) (mm1-null? (cdr (cdr %m22)))) (tac-bind (ws-natp e) (lambda (%v24) (tac-return (list 'ws_natSet %v24))))) ((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'ws_pr) (mm1-pair? (cdr %m22)) (mm1-pair? (cdr (cdr %m22))) (mm1-null? (cdr (cdr (cdr %m22))))) (let* ((a (car (cdr %m22))) (b (car (cdr (cdr %m22))))) (tac-bind (ws-setp a) (lambda (%v25) (tac-bind (ws-setp b) (lambda (%v26) (tac-return (list 'ws_prSet %v25 %v26)))))))) ((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'seq_cons) (mm1-pair? (cdr %m22)) (mm1-pair? (cdr (cdr %m22))) (mm1-null? (cdr (cdr (cdr %m22))))) (tac-bind (ws-seqp e) (lambda (%v27) (tac-return (list 'ws_seqSet %v27))))) ((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'ws_xMem) (mm1-null? (cdr %m22))) (tac-return 'ws_xMemSet)) (#true (tac-bind (ws-unfold e) (lambda (%v28) (ws-setp %v28)))) (else (mm1-error "match: no arm matches" %m22))))))))
				(values ws-seqp ws-setp)))
		(theorem F ws_xSizeNat () #"pNat (ws_memSize ws_xMod)"
			'(pMulNat (mpbir (bNatCong ws_getPages) (pSuccNat pZeroNat)) tu10000))
		(theorem F pub ws_xMemEq () #"ws_xMem = seq_rep mz (ws_memSize ws_xMod)"
			'(mEqTr
				(ws_appEq mEqId
					(ws_repEq
						(mEqTr (ws_minusEqN ws_lenEmpty)
							(ws_minusOf pZeroNat ws_xSizeNat (Dadd01 (La1i ws_xSizeNat) tru)))))
				(ws_appEmptyL (ws_repSeqZ ws_xSizeNat))))
		(theorem F ws_xMemSet () #"ws_isSet ws_xMem"
			'(mpbir (ws_isSetCong ws_xMemEq) (ws_seqSet (ws_repSeqZ ws_xSizeNat))))))
