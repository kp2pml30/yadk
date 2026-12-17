# Transpiled once from R3.1.3/stage/R3.1.2/fg/topA.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg topA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stage R3.1.2 fg sCall) F) R3.1.3/stage/R3.1.2/fg/sCall:)
		(prefix (only (R3.1.3 stage R3.1.2 fg sCtl) F) R3.1.3/stage/R3.1.2/fg/sCtl:)
		(only (R3.1.3 stage R2.3.2b yair irTyping) irt-app irt-pj)
		(only (R3.1.3 stage R3.1.2 fg run2a) append))
	(export F fgo-anl fgo-hyp fgo-rel fgo-code fgo-tag fgo-steps fgo-case fgo-rev fgo-disj fgo-root fgo-actEnd)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/topA"))
		(import-unit F R3.1.3/stage/R3.1.2/fg/sCall:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/sCtl:F)
		# Dispatcher: unpack the relation, then one step lemma per first instruction (`fg_ctShape`)
		(define (fgo-anl n) (if (= n 1) 'anl (list 'Lsyl 'anl (fgo-anl (- n 1)))))
		# In a case context `((ACT /\ (c = .. /\ disj)) /\ o = T)`
		(define fgo-hyp (fgo-anl 6))
		(define fgo-rel (list 'Lsyl 'anr (fgo-anl 5)))
		(define fgo-code
			(list 'mEqTrd (list 'Lsyl 'fgc_codeOf (list 'Lsyl (irt-pj 4 1) (list 'Lsyl 'anr (fgo-anl 4))))
				'(Lsyl anl (Lsyl anr anl))))
		(define fgo-tag '(sylc ws_prEq (sylc ws_prEq anr (La1i mEqId)) (La1i mEqId)))
		# Step lemmas in the order of `fg_ctShape`: fixed tag, or a pair with the left / right tag
		(define fgo-steps
			'((fg_sC32 f) (fg_sC64 f) (fg_sAdd l) (fg_sAdd r) (fg_sSub l) (fg_sSub r) (fg_sEq l) (fg_sEq r)
				(fg_sEqz l) (fg_sEqz r) (fg_sGet f) (fg_sSet f) (fg_sBlock l) (fg_sBlock r) (fg_sBr f)
				(fg_sBrIf f) (fg_sCall f) (fg_sRet f) (fg_sMem l) (fg_sMem r) (fg_sSize f)))
		(define (fgo-case st)
			(let ((%m0 st))
				(cond
					((and (mm1-pair? %m0) (mm1-pair? (cdr %m0)) (mm1-equal? (car (cdr %m0)) 'f)
							(mm1-null? (cdr (cdr %m0))))
						(let* ((th (car %m0))) (irt-app th fgo-hyp fgo-rel (list 'mEqTrd fgo-code fgo-tag))))
					((and (mm1-pair? %m0) (mm1-pair? (cdr %m0)) (mm1-equal? (car (cdr %m0)) 'l)
							(mm1-null? (cdr (cdr %m0))))
						(let* ((th (car %m0))) (irt-app th fgo-hyp fgo-rel '(Lsyl orl anr) fgo-code)))
					((and (mm1-pair? %m0) (mm1-pair? (cdr %m0)) (mm1-equal? (car (cdr %m0)) 'r)
							(mm1-null? (cdr (cdr %m0))))
						(let* ((th (car %m0))) (irt-app th fgo-hyp fgo-rel '(Lsyl orr anr) fgo-code)))
					(else (error "match: no arm matches" %m0)))))
		(define (fgo-rev l) (if (mm1-null? l) l (append (fgo-rev (cdr l)) (list (car l)))))
		(define (fgo-disj l)
			(if (mm1-null? (cdr l)) (list 'exp (fgo-case (car l)))
				(list 'eord (fgo-disj (cdr l)) (list 'exp (fgo-case (car l))))))
		# Root context `((X /\ A4) /\ root) /\ branch`
		(define (fgo-root th)
			(irt-app th (fgo-anl 4) (list 'Lsyl 'anr (fgo-anl 3))
				(list 'mEqTrd (list 'Lsyl 'fgc_codeOf (list 'Lsyl (irt-pj 4 1) (list 'Lsyl 'anr (fgo-anl 2))))
					'(Lsyl anl anr))))
		# Activation context `ACT /\ c = mz`
		(define fgo-actEnd
			(irt-app 'fg_sEnd (fgo-anl 5) (list 'Lsyl 'anr (fgo-anl 4))
				(list 'mEqTrd (list 'Lsyl 'fgc_codeOf (list 'Lsyl (irt-pj 4 1) (list 'Lsyl 'anr (fgo-anl 3))))
					'anr)))
		(theorem F pub fg_okRel ((M B D S class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> fg_ok M B D S d"
			(list 'exp
				(list 'Lmpd 'anr
					(list '!! 'fgc_relE 'aux1 'aux2 'aux3 'aux4 'aux5 'aux6 'aux7 'aux8 'aux9 'aux10 'aux11 'aux12 'aux13 'aux14 'aux15 'aux16 'aux17 'aux18
						(list 'Lmpd (list 'Lsyl (irt-pj 8 7) 'anr)
							(list 'eord (list 'exp (fgo-root 'fg_sCall)) (list 'exp (fgo-root 'fg_sEnd))))
						(list 'Lmpd (list 'Lsyl 'fg_ctShape (list 'Lsyl (irt-pj 8 4) 'anr))
							(list 'eord (list 'exp fgo-actEnd) (list '!! 'sem_eexd 'aux19 (list '!! 'sem_eexd 'aux20 (list '!! 'sem_eexd 'aux21 (list 'exp (list 'Lmpd '(Lsyl anr anr) (fgo-disj (fgo-rev fgo-steps)))))))))))))))
