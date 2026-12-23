# Proofs of `yb_layout P D -> obl_sims P D Q L S`, by the form of S. In the context there are the layout, the states and the
# step of the program, then D facts more
(define-library (backend object proof simtac)
	(import (owl toplevel) (backend object proof tac) (only (backend object proof text) decoder op-decoder))
	(export V nat mps congr elim guard inbody typed binds known fits store env states-of a-is b-is step sims let-parts named-parts lower-b ms2-set
		text-is text-let split let-op let-r let-to let-goes body-is let-body sim-let
		do-parts do-body do-goes sim-do)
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
		(define states-of (states 'anl))
		(define a-is (states 'anr 'anl))
		(define b-is (states 'anr 'anr))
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
		# the value have the sets HT and HY. (GIVE D LF A-IS SIDES NEXT GOOD) proves the step in the context without those names.
		# (VAL-IS EQ DOWN), if there, proves that the value with the names is that one, DOWN of a proof without them
		(define (let-goes layout d ht hy text value known names code give . val-is)
			(let* ((k (+ d 1)) (up-1 (λ (p) `(Lsyl ,p anl))) (good (mps `(obl_letGood ,ht ,hy ,V ,V ,V ,V ,V) `(iand ,(inbody k) ,(up-1 known)) 'anr))
					(names (cons `(x1 ,nat) names)) (down (λ (p) `(Lsyl ,p ,(up (length names))))))
				`(!! opsUse d1 (La1i ,(pS V V `(abp_setSet ,V (xSetP ,nat (xSetP ,ht ,hy))) 'sxd_trSet)) ,(mps 'obl_meetsGoes
					(with-names names (λ (lf eq)
						(let ((g-is (congr 'congr_yb_set same (eq 'x1 #f) (if (pair? val-is) ((car val-is) eq down) same))) (nonzero (fst `(Lsyl obl_fitsLet ,(inbody k 'anl)))))
							(give k lf (lf `(= a (yb_state m t ,code)) (up-1 text))
								(λ (with-store?) (if with-store?
									(lf '(and LAYOUT (and STATE (not (= x1 mz)))) `(iand ,(layout k) (iand (iand ,(store k) ,(env k)) ,nonzero)))
									(lf '(and LAYOUT (and ENV (not (= x1 mz)))) `(iand ,(layout k) (iand ,(env k) ,nonzero)))))
								(mps 'obl_nextG g-is (down (mps 'obl_goodNext good (store k))))
								(mps 'obl_goodG g-is (down good))))))
					(mps 'obl_letEnd (let-r k) (up-1 value) 'anr)))))
		(define (body-is d eq lowered facts body)
			`(mEqTrd ,(a-is d) ,(congr 'congr_yb_state same same
				`(mEqTrd (Lsyl congr_sxd_term (mEqTrd (sylc ,eq ,(typed d) ,(binds d)) ,lowered)) ,(cdr ((decoder facts) body))))))
		# the text of a let of the op F of the program that becomes (BODY REST) by LOWERED, REST the code after it
		(define (let-body d f lowered facts body)
			(let* ((form (λ path (apply pth (cons `(Lsyl obl_formLet ,(typed d)) path)))) (rest `(ol_term k (sx_Cons (sx_kBind x (ol_result ,f)) e0)))
					(rest-ty `(sylc ol_termTy ,(form 'anr 'anr)
						(sylc sx_isList_Cons (Lsyl sx_isOBind_el (sylc sx_isOBind_kBind ,(form 'anl) (Lsyl ol_resultTy ,(form 'anr 'anl)))) ,(binds d)))))
				(body-is d 'obq_termLet lowered (append `((x . ,(form 'anl)) (,rest . ,rest-ty)) facts) (body rest))))

		# --A do, in the same way
		(define (do-parts . forms) (λ (d) (fold (λ (p f) `(Lsyl ,f ,p)) `(Lsyl anl (Lsyl obl_formDo ,(typed d))) forms)))
		(define (sim-do op-set yod body)
			(sims `(Lmpd ,(mps `(!! obl_doStep v2 n2 i2 e2 ,op-set) `(iand ,(typed 0) ,yod) (step 0)) ,(elim '(v2 n2 i2 e2) body))))
		(define (do-body d lowered facts body)
			(let* ((rest '(ol_term k e0)) (rest-ty `(sylc ol_termTy (Lsyl anr (Lsyl obl_formDo ,(typed d))) ,(binds d))))
				(body-is d 'obq_termDo lowered (cons (cons rest rest-ty) facts) (body rest))))
		# HH is the set of the store of the program after it, CHANGES that it is that and that nothing else changes
		(define (do-goes layout d hh text changes names code give)
			(let ((k (+ d 1)))
				`(!! opsUse d1 (La1i ,(pS hh V V 'sxd_trSet)) ,(mps 'obl_meetsGoes
					(with-names names (λ (lf eq)
						(give k lf (lf `(= a (yb_state m t ,code)) `(Lsyl ,text anl))
							(lf '(and LAYOUT STATE) `(iand ,(layout k) (iand ,(store k) ,(env k))))
							`(Lsyl (obl_relGood ,hh ,V ,V ,V ,V ,V) ,(lf '(and BODY STATE) `(iand (Lsyl obl_inDo ,(inbody k)) anr))))))
					(mps 'obl_doEnd (let-r k) `(Lsyl ,changes anl) 'anr)))))))
