# The widths of the term of each site of a term that fits agree with the types of the site
(define-library (backend amd64-bootstrap proof sx sfit2)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (backend amd64-bootstrap proof sx lits) lit)
		(only (backend amd64-bootstrap proof sx gind) refl h exps set-of bb-inv fx sn)
		(only (backend amd64-bootstrap proof sx sym) abs-sym abs-unfolds abs-unfold-name abs-mm0)
		(prefix (only (backend amd64-bootstrap proof sx lsite) F) backend/amd64-bootstrap/proof/sx/lsite:)
		(prefix (only (backend amd64-bootstrap proof sx tyof) F) backend/amd64-bootstrap/proof/sx/tyof:)
		(prefix (only (backend amd64-bootstrap proof sx fop) F) backend/amd64-bootstrap/proof/sx/fop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/sfit2"))
		(import-unit F backend/amd64-bootstrap/proof/sx/lsite:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/tyof:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/fop:F)
		(define (s . xs) (apply string-append xs))
		(define (up p) `(Lsyl ,p anl))
		(define (up2 p) (up (up p)))
		(define (up3 p) (up (up2 p)))
		(define (mset p) `(Lsyl (bi2i mSetEq) ,p))
		(define (ne a b) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne a b))))
		# --The type of a let's value, and its type in the sites, at each form of op
		(generate F (λ (env mutation) (abs-unfolds env '(ab_ty ab_lty))))
		(define options
			(list
				'(intros sx_Z_set sx_B0_set sx_B1_set sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el ws_prSet)
				(cons 'rules (list (abs-unfold-name 'ab_ty) (abs-unfold-name 'ab_lty)))
				'(equations)
				'(congs sx_indCong)
				'(ctors ws_pr)))
		# the op forms: the name, the variables; those whose let has a width, those of width 0, and a shift right, which keeps its operand's
		(define (form n vars) (list n vars (cons (string->symbol (string-append "sx_b" n)) vars)))
		(define typed
			(list (form "Const" '(W C)) (form "Add" '(W Y Z)) (form "Sub" '(W Y Z)) (form "Zext" '(W Y)) (form "Trunc" '(W Y)) (form "Shl" '(W K Y))
				(form "Eq" '(Y Z)) (form "Ltu" '(Y Z)) (form "Load" '(Y K)) (form "Word" '(Y)) (form "Read" '(D P W)) (form "Write" '(D P W)) (form "Mmap" '(W))))
		(define empty (list (form "Addr" '(B)) (form "Code" '(S Y)) (form "Store" '(Y K V)) (form "Forget" '(Y W))))
		(define shr (form "Lshr" '(K Y)))
		(define (tyg f) (list (string->symbol (string-append "abf_ty" (car f))) (cons 'G (cadr f)) '() `(ab_ty ,(caddr f) G)))
		(define (ltyg f) (list (string->symbol (string-append "abf_lty" (car f))) (cons 'BS (cons 'E (cadr f))) '() `(ab_lty BS ,(caddr f) E)))
		(define goals (append (map tyg (append typed empty (list shr))) (map ltyg (append typed (list shr)))))
		(generate F
			(λ (env mutation)
				(map (λ (d) (if (eq? (car d) 'pub) (cons 'local (cdr d)) d)) (abs-sym env 'absw options goals))))
		# --The widths of a binding consed
		(define a1c (tr '(Lsyl abs_a1Cg (La1i sx_arg1Node)) '(La1i sx_arg1Node)))
		(define cond-c `(Lsyl Teqeq1 (sylc nat_eqEq ,a1c ,refl)))
		(define bd-sized '(ax_mp sxt_BindSized sx_isListSized))
		(theorem F local abf_widthStep ((X1 X2 class))
			#"sx_sized X1 -> ws_isSet X1 -> ws_isSet X2 -> ab_width X1 X2 = ws_if (sx_head X1 = sym_Nil) sx_Z (ws_if (nat_eq (sx_arg1 (sx_arg1 X1)) X2 = sx_True) (sx_arg2 (sx_arg1 X1)) (ab_width (sx_arg2 X1) X2))"
			`(exp (exp ,(tr `(sylc ab_width_eq (Lsyl anr anl) anr) `(Lsyl ws_ifT (mpbird (La1i (ax_mp ws_fstPr sx_sizedEq)) (Lsyl anl anl)))
				`(sxn_syl3 ws_ifEq (Lsyl Teqeq1 (Lsyl sx_headEq ,fx)) ,refl
					(sxn_syl3 ws_ifEq (Lsyl Teqeq1 (sylc nat_eqEq (Lsyl abs_a1Cg (Lsyl abs_a1Cg ,fx)) ,sn)) (Lsyl abs_a2Cg (Lsyl abs_a1Cg ,fx))
						,(tr '(La1i ab_width__rc_app) `(sylc ab_widthEq (Lsyl abs_a2Cg ,fx) ,sn))))))))
		(theorem F local abf_widthCons ((X W G N class))
			#"sx_isNat X -> sx_isNat W -> sx_isList sxt_Bind G -> sx_isNat N -> ab_width (sx_Cons (sx_bind X W) G) N = ws_if (nat_eq X N = sx_True) W (ab_width G N)"
			(lets ((cT `(sylc sx_isList_Cons (Lsyl sx_isBind_el (sylc sx_isBind_bind ,(h 1 4) ,(h 2 4))) ,(h 3 4)))
					(stp `(Lmpd (Lsyl sx_indSet ,(h 4 4)) (Lmpd (Lsyl sx_indSet ,cT) (Lsyl abf_widthStep (Lsyl ,bd-sized ,cT))))))
				`(exp (exp (exp ,(tr stp `(Lsyl ws_ifF ,(ne 'Cons 'Nil))
					`(sxn_syl3 ws_ifEq ,cond-c ,(tr '(Lsyl abs_a2Cg (La1i sx_arg1Node)) '(La1i sx_arg2Node)) (sylc ab_widthEq (La1i sx_arg2Node) ,refl))))))))
		(def F pub abs_wt ((G E class) (dummy y set)) wff
			#"A. y (sx_isNat y -> paLT mz (natv (ab_width G y)) -> (ab_has E y = sx_True /\ ab_tlook E y = sx_bBv (ab_width G y)))")
	))
