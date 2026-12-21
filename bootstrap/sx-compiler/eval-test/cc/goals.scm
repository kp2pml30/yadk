# The goals of tests/tmpl, tests/front and tests/emit: the frontend's templates on literals; the
# frontend on the octet example module (elab/tests/sx/data/mods/ex.sxv), a template per suffix of
# its body, its memory; the backend's encoders of the instructions the example compiles to; the base's
# recursion (track C's, as E exports it) over lists and options of Nat
(define-library (bootstrap sx-compiler eval-test cc goals)
	(import (owl toplevel) (only (bootstrap sx lang sx) number->nat) (only (bootstrap sx-compiler eval-test cc lits) cc-goal)
		(only (bootstrap sx-compiler src fe tmpl) fe-tAdd fe-tConst fe-tGet fe-tBlock fe-tCall fe-brCode fe-cRet fe-i23)
		(only (bootstrap sx-compiler src fe front) fe-tmpl fe-hval fe-hz)
		(only (bootstrap sx-compiler src bk emit) c-bk-eMovI c-bk-eMovR c-bk-eAdd c-bk-eLd c-bk-eSt c-bk-le32 c-bk-eShr c-bk-pad c-p4-eLoad8
			c-p4-eStore8 c-bk-eJrcxz)
		(only (bootstrap sx-compiler src base) bool-and nat-sub list-len list-nth-or list-concat list-take list-rep list-append))
	(export tmpl-goals front-goals emit-goals rec-goals)
	(begin
		(define (n k) (number->nat k))
		(define (sym . parts) (string->symbol (string-concatenate (map (λ (p) (if (symbol? p) (symbol->string p) p)) parts))))

		(define tmpl-goals
			(list
				(cc-goal 'ev_i23 "c_" 'fe-i23 fe-i23)
				(cc-goal 'ev_brCode "c_" 'fe-brCode fe-brCode (n 1) 'CNil)
				(cc-goal 'ev_tAdd "c_" 'fe-tAdd fe-tAdd 'CNil)
				(cc-goal 'ev_tConst "c_" 'fe-tConst fe-tConst (n 5) 'CNil)
				(cc-goal 'ev_tGet "c_" 'fe-tGet fe-tGet (n 2) (fe-cRet))
				(cc-goal 'ev_tBlock "c_" 'fe-tBlock fe-tBlock (n 0) (n 1) (fe-cRet) 'CNil)
				(cc-goal 'ev_tCall "c_" 'fe-tCall fe-tCall (n 1) (n 2) (n 3) (n 0) (fe-cRet) 'CNil)))

		(define (value d) (cond ((integer? d) (n d)) ((pair? d) (cons (car d) (map value (cdr d)))) (else d)))

		(define ex
			(value
				'(Module
					(SCons
						(Func (SCons I32 SNil) (SCons I32 SNil) SNil
							(CCons (C32 0) (CCons (C32 683) (CCons (Store 0 0) (CCons (C32 0) (CCons (Load 0 0) (CCons (C32 171) (CCons S32
								(CCons (Load 0 65535) (CCons (Load 0 1) (CCons (C32 1) (CCons S32 (CCons (Load 0 65535) CNil))))))))))))
							2)
						SNil)
					1
					(SCons 0 (SCons 1 SNil)))))

		(define body (list-ref (cadr (cadr ex)) 4))

		(define front-goals
			(append
				(let loop ((c body) (i 0))
					(if (eq? c 'CNil)
						(list (cc-goal (sym "ev_tmpl" (number->string i 10)) "c_" 'fe-tmpl fe-tmpl ex c))
						(cons (cc-goal (sym "ev_tmpl" (number->string i 10)) "c_" 'fe-tmpl fe-tmpl ex c) (loop (caddr c) (+ i 1)))))
				(list
					(cc-goal 'ev_hz "c_" 'fe-hz fe-hz ex)
					(cc-goal 'ev_hval0 "c_" 'fe-hval fe-hval ex (n 0))
					(cc-goal 'ev_hval1 "c_" 'fe-hval fe-hval ex (n 1))
					(cc-goal 'ev_hval5 "c_" 'fe-hval fe-hval ex (n 5)))))

		(define emit-goals
			(list
				(cc-goal 'ev_movI "" 'c-bk-eMovI c-bk-eMovI (n 9) (n #x123456789abcdef0))
				(cc-goal 'ev_movR "" 'c-bk-eMovR c-bk-eMovR (n 2) (n 11))
				(cc-goal 'ev_add "" 'c-bk-eAdd c-bk-eAdd (n 1) (n 0))
				(cc-goal 'ev_ld "" 'c-bk-eLd c-bk-eLd (n 1) (n 65536))
				(cc-goal 'ev_st "" 'c-bk-eSt c-bk-eSt (n 9) (n 683))
				(cc-goal 'ev_le32 "" 'c-bk-le32 c-bk-le32 (n #xdeadbeef))
				(cc-goal 'ev_shr "" 'c-bk-eShr c-bk-eShr (n 32))
				(cc-goal 'ev_pad "" 'c-bk-pad c-bk-pad (n 10))
				(cc-goal 'ev_load8 "" 'c-p4-eLoad8 c-p4-eLoad8)
				(cc-goal 'ev_store8 "" 'c-p4-eStore8 c-p4-eStore8)
				(cc-goal 'ev_jrcxz "" 'c-bk-eJrcxz c-bk-eJrcxz (n 12))))

		(define los (value '(Cons (Some 1) (Cons None (Cons (Some 3) Nil)))))

		(define rec-goals
			(list
				(cc-goal 'ev_and "" 'bool-and bool-and 'True 'False)
				(cc-goal 'ev_sub "" 'nat-sub nat-sub (n 9) (n 5))
				(cc-goal 'ev_subLt "" 'nat-sub nat-sub (n 5) (n 9))
				(cc-goal 'ev_len "" 'list-len list-len los)
				(cc-goal 'ev_nth "" 'list-nth-or list-nth-or los (n 2) 'None)
				(cc-goal 'ev_nthOut "" 'list-nth-or list-nth-or los (n 7) (value '(Some 0)))
				(cc-goal 'ev_take "" 'list-take list-take los (n 2))
				(cc-goal 'ev_rep "" 'list-rep list-rep (n 3) (value '(Some 2)))
				(cc-goal 'ev_app "" 'list-append list-append los los)
				(cc-goal 'ev_concat "" 'list-concat list-concat (value `(Cons ,los (Cons Nil (Cons (Cons None Nil) Nil)))))))))
