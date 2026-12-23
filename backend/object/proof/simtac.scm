# Proofs of `yb_layout P D -> obl_sims P D Q L S`, by the form of S. In the context there are the layout, the states and the
# step of the program, then D facts more
(define-library (backend object proof simtac)
	(import (owl toplevel) (backend object proof tac) (only (backend object proof text) op-decoder))
	(export V nat mps congr elim guard inbody typed binds known fits store env a-is step sims let-parts named-parts lower-b ms2-set
		text-is text-let split let-op let-r let-to let-goes sim-let)
	(begin
		(define V 'xSetS)
		(define nat 'sxd_natvSet)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define (ms2-set p) `(obl_msSetC (obl_msSetC ,p)))
		(define (guard d) `(Lsyl anll ,(up d)))
		(define (states . path) (λ (d . more) (apply pth (cons (up d) (cons 'anlr (append path more))))))
		(define inbody (states 'anl 'anl))
		(define typed (states 'anl 'anl 'anl 'anl))
		(define binds (states 'anl 'anl 'anr 'anl))
		(define known (states 'anl 'anl 'anr 'anr 'anl))
		(define fits (states 'anl 'anl 'anr 'anr 'anr))
		(define store (states 'anl 'anr 'anl))
		(define env (states 'anl 'anr 'anr))
		(define a-is (states 'anr 'anl))
		(define (step d) `(sylc xElL (Lsyl xEq1 ,((states 'anr 'anr) d)) (Lsyl anr ,(up d))))
		(define (sims p) `(!! obl_simsI a0 b0 e0 m0 t0 h0 n0 g0 v0 p0 q0 r0 ,p))

		# --A let
		# the types of the operands of its op, by the forms of that, the outermost first; then for each of NAMES its part
		(define (let-parts . forms) (λ (d) (fold (λ (p f) `(Lsyl ,f ,p)) `(Lsyl anl (Lsyl anr (Lsyl obl_formLet ,(typed d)))) forms)))
		(define (named-parts parts names)
			(λ (d)
				(let loop ((names names) (p (parts d)))
					(if (null? (cdr names)) (list (cons (car names) p)) (cons (cons (car names) (fst p)) (loop (cdr names) (snd p)))))))
		(define (lower-b eq) `(La1i (Teqtr obq_letB (ax_mp mEqId (ax_mp ,eq (ax_mp mEqId sx_bLet_eq))))))
		# its text, if LOWERED is that it becomes 1 op, and IS the type of that and its value
		(define (text-is d lowered is)
			`(mEqTrd ,(a-is d) ,(congr 'congr_yb_state same same
				`(mEqTrd ,(mps 'obl_textLet `(iand (iand ,(typed d) ,(binds d)) ,same) `(iand ,lowered ,(car is)))
					(sylc xPairEq ,same (sylc xPairEq ,same (sylc xPairEq ,(cdr is) ,same)))))))
		# for the op B, by the types FACTS and the values VALUES of the names in that
		(define (text-let lowered b facts . values)
			(λ (d) (text-is d lowered ((apply op-decoder (cons (facts d) values)) b))))
		# the step of an op with the set OP-SET that YOD decodes to; then the op and the next state, 1 fact
		(define (sim-let op-set yod body)
			(sims `(Lmpd ,(mps `(!! obl_letStep v2 n2 i2 e2 ,op-set) `(iand ,(typed 0) ,yod) (step 0)) ,(elim '(v2 n2 i2 e2) body))))
		# INV gives X /\ END: END is 1 fact more, and REST goes on from X
		(define (split inv rest) `(Lmpd ,(snd inv) (exp (Lmpd (Lsyl ,(fst inv) anl) ,rest))))
		(define (let-op d) (fst (at d 1)))
		(define (let-r d) `(iand (Lsyl anr ,(up d)) ,(pth (at d 1) 'anr 'anr)))
		# The end: LAYOUT is that of the output, by the depth, TEXT that of the let, VALUE of the value of the program and what it
		# changes, KNOWN what is known of that. By what the op of the output does
		(define (let-to layout d sets text value known does)
			(mps `(obl_letTo ,@sets) `(iand (iand ,(layout d) (iand ,(inbody d) (iand ,(store d) ,(env d)))) ,text) (let-r d) value `(iand ,known ,does)))
		# By a lemma for the first step of the output, whose text is CODE with x1 and the names of NAMES, with their sets. The type and
		# the value have the sets HT and HY. (GIVE D LF A-IS SIDES NEXT GOOD) proves the step in the context without those names
		(define (let-goes layout d ht hy text value known names code give)
			(let* ((k (+ d 1)) (up-1 (λ (p) `(Lsyl ,p anl))) (good (mps `(obl_letGood ,ht ,hy ,V ,V ,V ,V ,V) `(iand ,(inbody k) ,(up-1 known)) 'anr))
					(names (cons `(x1 ,nat) names)) (down (λ (p) `(Lsyl ,p ,(up (length names))))))
				`(!! opsUse d1 (La1i ,(pS V V `(abp_setSet ,V (xSetP ,nat (xSetP ,ht ,hy))) 'sxd_trSet)) ,(mps 'obl_meetsGoes
					(with-names names (λ (lf eq)
						(let ((g-is `(opsSym ,(eq #f '(yb_set g x1 VAL)))) (nonzero (fst `(Lsyl obl_fitsLet ,(inbody k 'anl)))))
							(give k lf (lf `(= a (yb_state m t ,code)) (up-1 text))
								(λ (with-store?) (if with-store?
									(lf '(and LAYOUT (and STATE (not (= x1 mz)))) `(iand ,(layout k) (iand (iand ,(store k) ,(env k)) ,nonzero)))
									(lf '(and LAYOUT (and ENV (not (= x1 mz)))) `(iand ,(layout k) (iand ,(env k) ,nonzero)))))
								(mps 'obl_nextG g-is (down (mps 'obl_goodNext good (store k))))
								(mps 'obl_goodG g-is (down good))))))
					(mps 'obl_letEnd (let-r k) (up-1 value) 'anr)))))))
