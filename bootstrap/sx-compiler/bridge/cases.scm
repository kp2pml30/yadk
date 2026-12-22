# Proof-term helpers over the decoded YAIR terms and ops, shared by `bridge/pred` and `bridge/dir`:
#   (op-ind CG BODY)   `sx_isc_Op T X -> q X` by `sx_isc_OpInd`, CG the congruence of `q`, (BODY head equation tag rest)
#                      the case's `q`; it uses `sxb_apSet1T` at the bound `g` and hypothesis `hG` of the theorem
#   (tm-info H N)      per `Term` rule (head, premises) in `tm-cases`: its equation, component sethoods, tag, second
#                      component's sethood, arity; it uses `bridge/pred`'s `sxc_opSet` at `g`, `hG` and `sxc_efS`
(define-library (bootstrap sx-compiler bridge cases)
	(import (owl toplevel)
		(only (model yair irData) ir_numNe ir_numSet))
	(export rep ps hq appl app mpl cz1 st1 nset nne hd pj wrap node op-cases op-rest op-ind tm-cases tm-info)
	(begin
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (ps a b) `(sylc ir_pairIsSet ,a ,b))
		(define (hq h) `(Lsyl Teqeq1 (Lsyl sx_headEq ,h)))
		(define (appl thm hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(La1i ,thm) hs))
		(define (app thm . hs) (appl thm hs))
		(define (mpl thm hs) (fold (λ (acc h) `(ax_mp ,h ,acc)) thm hs))
		(define cz1 '(La1i ir_czIsSet))
		(define st1 '(La1i ir_setIsSet))
		(define (nset k) `(La1i ,(if (= k 14) 'sxc_n14Set (ir_numSet k))))
		(define (nne m n) `(La1i ,(ir_numNe m n)))
		# in a context, `sx_head Y = S` of a node `Y` of head `S`
		(define hd '(mEqTrd (Lsyl sx_headEq (La1i mEqId)) (La1i sx_headNode)))
		# premise `i` of `n` in the context `exp` makes of `n` premises
		(define (pj n i) (cond ((= n 1) 'Lid) ((= i n) 'anr) (else `(Lsyl ,(pj (- n 1) i) anl))))
		(define (wrap n body) (cond ((= n 0) `(ax_mp ir_czIsSet ,body)) ((= n 1) body) (else `(exp ,(wrap (- n 1) body)))))
		(define (node h n) `(La1i ,(mpl (string->symbol (string-append "sx_" (symbol->string h) "_set")) (rep 'ws_setSet n))))
		# per `Op` rule in `sx_isc_OpInd`'s order: head, premises, equation `sxb_op G (sx_K ..) = ir_fK ..`, tag
		(define op-cases
			'((fEq64 0 sxb_opEq64 2) (fAdd64 0 sxb_opAdd64 3) (fSub64 0 sxb_opSub64 4) (fZext8 0 sxb_opZext8 5) (fLoad8 0 sxb_opLoad8 6)
				(fLtU64 0 sxb_opLtU64 11) (fTrunc8 0 sxb_opTrunc8 12) (fShr32 0 sxb_opShr32 13) (fShl32 0 sxb_opShl32 14)
				(fLoad64 0 sxb_opLoad64 15) (fConst1 1 sxb_opConst1 0) (fConst64 1 sxb_opConst64 1) (fGet 1 sxb_opGet 7) (fAddr 2 sxb_opAddr 8) (fMem 1 sxb_opMem 9)
				(fTable 2 sxb_opTable 10)))
		# sethood of the decoded op's second component
		(define (op-rest h)
			(case h
				((fConst1 fConst64) '(Lsyl ws_natSet (Lsyl natvNat Lid)))
				((fGet) '(Lsyl sxb_tySet anl))
				((fAddr) (ps '(Lsyl (!! sxb_apSet1T g hG) (Lsyl sx_elOf anl)) '(Lsyl sxb_tySet (Lsyl anl (Lsyl sxc_iltT anr)))))
				((fMem) '(Lsyl sxb_idxSet Lid))
				((fTable) (ps '(Lsyl sxb_idxSet anl) '(Lsyl sxb_tySet (Lsyl anl anr))))
				(else cz1)))
		(define (op-ind cg body)
			`(Lsyl (!! sx_abE x v ,cg) (!! sx_isc_OpInd a b
				,@(map (λ (c) (lets ((h (car c)) (n (cadr c)))
						(wrap n `(sylc (!! sx_abI x v ,cg) ,(node h n) ,(body h `(La1i ,(caddr c)) (cadddr c) (op-rest h))))))
					op-cases))))
		(define tm-cases '((op 4) (eff 4) (br 5) (jmp 2) (exit 1)))
		(define (tm-info h n)
			(lets ((q (λ (i) (pj n i)))
					(ix (λ (i) `(Lsyl sxb_idxSet ,(q i)))) (il (λ (i) `(Lsyl sxb_ilSet ,(q i)))) (tm (λ (i) `(Lsyl sxb_tmSet ,(q i)))))
				(case h
					((op eff)
						(let ((o (if (eq? h 'op) `(Lsyl (!! sxc_opSet g hG) ,(q 1)) `(Lsyl sxc_efS ,(q 1)))))
							(list (app (if (eq? h 'op) 'sxb_tmOp 'sxb_tmEff) (q 1) (q 2) (q 3) o) (list o (il 2) (tm 3))
								(if (eq? h 'op) 0 1) (ps o (ps (il 2) (tm 3))) 3)))
					((br) (list (app 'sxb_tmBr (q 1) (q 2) (q 4)) (list (ix 1) (tm 2) (tm 4)) 2 (ps (ix 1) (ps (tm 2) (tm 4))) 3))
					((jmp) (list (app 'sxb_tmJmp (q 1) (q 2)) (list (ix 1) (il 2)) 3 (ps (ix 1) (il 2)) 2))
					(else (list (app 'sxb_tmExit (q 1)) (list (ix 1)) 4 (ix 1) 1)))))))
