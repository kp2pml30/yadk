# The case equations of the index searches `c_bk_tix_go`, `c_p4c_hix_go`, `c_bk_blk_go__at_cv_eq`, by E's `F_eq`
(define-library (bootstrap sx-compiler bridge findeq)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx-compiler decode nat eqs) sxn-case)
		(prefix (only (bootstrap sx-compiler export bk cv) F) bootstrap/sx-compiler/export/bk/cv:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/findeq"))
		(import-unit F bootstrap/sx-compiler/export/bk/cv:F)
		(define (c . xs) (λ (env) (apply sxn-case (append (cons env xs) (list '() #t)))))
		(define (is X s) (list 'wceq (list 'sx_head X) (list s)))
		(define (isnt X s) (list 'wn (is X s)))
		(define (search f s key)
			(define (n x) (string->symbol (string-append "sxf_" s x)))
			(define pre '((ws_isSet L) (ws_isSet H) (ws_isSet R) (ws_isSet F) (sx_sized L)))
			(define hit (list 'wceq key '(sx_True)))
			(define (next fl) (list f '(sx_arg2 L) 'H '(nat_inc R) fl))
			(list
				(c (n "Nil") f '(L H R F) (append pre (list (is 'L 'sym_nil))) 'F)
				(c (n "HitN") f '(L H R F) (append pre (list (isnt 'L 'sym_nil) hit (is 'F 'sym_None))) (next '(sx_Some R)))
				(c (n "HitS") f '(L H R F) (append pre (list (isnt 'L 'sym_nil) hit (isnt 'F 'sym_None))) '(sx_None))
				(c (n "Miss") f '(L H R F) (append pre (list (isnt 'L 'sym_nil) (list 'wn hit))) (next 'F))))
		(define cases
			(append
				(search 'c_bk_tix_go "tix" '(c_idx_eq (sx_arg1 (sx_arg1 L)) H))
				(search 'c_p4c_hix_go "hix" '(c_idx_eq (sx_arg1 (sx_arg1 L)) H))
				(search 'c_bk_blk_go__at_cv_eq "blk" '(cv_eq (c_bk_bv (sx_arg1 L)) H))))
		(generate F (λ (env m) (map (λ (c) (c env)) cases)))))
