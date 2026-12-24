# What a form means by each rule of `lt_formsRule`, and the frame of its 1 value for the forms behind it
(define-library (frontend lisp push tops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push opens) mp*)
		(prefix (only (frontend lisp push means) F) frontend/lisp/push/means:)
		(prefix (only (frontend lisp push opens) F) frontend/lisp/push/opens:)
		(prefix (only (frontend lisp push groups) F) frontend/lisp/push/groups:)
		(prefix (only (frontend lisp push params) F) frontend/lisp/push/params:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/tops"))
		(import-unit F frontend/lisp/push/means:F)
		(import-unit F frontend/lisp/push/opens:F)
		(import-unit F frontend/lisp/push/groups:F)
		(import-unit F frontend/lisp/push/params:F)

		# -- The rules
		(theorem F lctExprC ((S D E A B C class)) #"S = A /\ (D = B /\ E = C) -> (lt_expr S D E <-> lt_expr A B C)" (proof (by congr)))
		(define step '(:steps (by decide lt_free lt_expr (same lctExprC lpmFreeC))))
		(define (with-1 side x y) (str "((((" side " /\\ x = " x ") /\\ z = " x ") /\\ y = " y ") /\\ x es. i) /\\ z es. i -> loForms i y"))
		(define (goes side x y) (str side " /\\ sx_ind lt_formsRule (" x ") -> sx_ind lt_formsRule (" y ")"))
		(define (let-set n a b) `(5 7 (2 (2 ,n 0 . 0) . ,b) 7 ,a 6 . 0))

		(define run-side #"(lt_expr s a e /\ w = lm_pair a d)")
		(define run-from "pr s (pr d f)")
		(define run-to "pr s (pr w (lt_let u1 e f))")
		(theorem F lctRunStep ((s a d e f w x z y i set)) (with-1 run-side run-from run-to) step)
		(theorem F lctRun ((s a d e f w set)) (goes run-side run-from run-to) (close-1 'loFormsAt 'lctRunStep `(s w . ,(let-set 1 'e 'f)) 'anl 'anr))
		(define def-side #"((lt_free n /\ (lt_expr s a e /\ ~ lt_isLam e)) /\ w = lm_pair (lt_l3 lt_define n a) d)")
		(define def-from "pr (lt_add s n) (pr d f)")
		(define def-to "pr s (pr w (lt_let n e f))")
		(theorem F lctDefStep ((s n a d e f w x z y i set)) (with-1 def-side def-from def-to) step)
		(theorem F lctDef ((s n a d e f w set)) (goes def-side def-from def-to) (close-1 'loFormsAt 'lctDefStep `(s w . ,(let-set 'n 'e 'f)) 'anl 'anr))
		(define named-side #"((lt_free n /\ lt_expr (lt_add s n) a (lm_lam q b)) /\ w = lm_pair (lt_l3 lt_define n a) d)")
		(define named-to "pr s (pr w (lt_let n (lm_rec (yb_set mz n (pr q b)) (lm_var n)) f))")
		(define one-set '(smSetSet (xSetN pZeroNat) (xSetP xSetS (xSetP xSetS xSetS))))
		(theorem F lctNamedStep ((s n a d q b f w x z y i set)) (with-1 named-side def-from named-to) step)
		(theorem F lctNamed ((s n a d q b f w set)) (goes named-side def-from named-to)
			(close-1 'loFormsAt 'lctNamedStep `(s w . ,(let-set 'n `(3 ,(the 'one one-set) 0 . n) 'f)) 'anl 'anr))
		(define F
			(fold (over-classes '()) F
				(list (list 'lctRun '(s a d e f w) (goes run-side run-from run-to)) (list 'lctDef '(s n a d e f w) (goes def-side def-from def-to))
					(list 'lctNamed '(s n a d q b f w) (goes named-side def-from named-to)))))

		# -- 1 name as the parameters of a lambda
		(define F (fold (over-classes '()) F (list (list 'lwqArityArg '(q n x) #"pNat n /\ lpg_arity q n -> lpg_arity (lm_qArg x q) (ms n)"))))
		(theorem F lctArity ((x set)) #"lpg_arity (lm_qArg x lm_qEnd) u1"
			`(ax_mp (ax_mp (iani pZeroNat lwqArityEnd) (lwqArityArgAt ,(tset '(0 . 0)) (xSetN pZeroNat) xSetS)) (bi1i (ax_mp (iani mEqId (ax_mp sxb_u1 Teqcom)) lwqArityC))))
		(define names-set '(lnAddSet (xSetN pZeroNat) xSetS))
		(define params-step '(:steps (by decide lt_free (same lpmFreeC))))
		(theorem F lctNoneStep ((y i set)) #"mz = mz /\ y = pr lm_nil (pr lm_qEnd mz) -> loParams i y" params-step)
		(theorem F lctNone () #"lt_params lm_nil lm_qEnd mz" `(ax_mp mEqId ,(close-0 'loParamsAt 'lctNoneStep '((0 . 0) (0 . 0) . 0))))
		(theorem F lctNoName ((n set)) #"~ n ec. mz" '(mt sx_elOf lnNot0))
		(theorem F lctOneStep ((n w x z y i set))
			#"((((((lt_free n /\ ~ n ec. mz) /\ w = lm_one n) /\ x = pr lm_nil (pr lm_qEnd mz)) /\ z = pr lm_nil (pr lm_qEnd mz)) /\ y = pr w (pr (lm_qArg n lm_qEnd) (lt_add mz n))) /\ x es. i) /\ z es. i -> loParams i y"
			params-step)
		(theorem F lctOne ((n w set)) #"lt_free n /\ w = lm_one n -> lt_params w (lm_qArg n lm_qEnd) (lt_add mz n)"
			(close-1 'loParamsAt 'lctOneStep `(w (2 n 0 . 0) . ,(the 'names names-set)) '(iand (iand anl (La1i lctNoName)) anr) '(La1i lctNone)))
		(define F (fold (over-classes '()) F (list (list 'loParamsFun '(c d q t r u) #"(lt_params c q t /\ lt_params d r u) /\ c = d -> q = r /\ t = u"))))
		# so the parameters `(N)` are N and nothing else
		(theorem F lctOneIs ((n w q t set)) #"(lt_free n /\ w = lm_one n) /\ lt_params w q t -> q = lm_qArg n lm_qEnd /\ t = lt_add mz n"
			`(Lsyl (loParamsFunAt xSetS xSetS xSetS xSetS ,(tset '(2 n 0 . 0)) ,names-set) (iand (iand anr (Lsyl lctOne anl)) ,refl)))
		(define F (fold (over-classes '()) F
				(list (list 'lctOneIs '(n w q t) #"(lt_free n /\ w = lm_one n) /\ lt_params w q t -> q = lm_qArg n lm_qEnd /\ t = lt_add mz n"))))))
