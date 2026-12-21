# The case equations of the source checks' searches `c_src_blockAt__at_cv_eq` and `c_src_tableAt`, by E's `F_eq`
(define-library (bootstrap sx-compiler bridge srcw)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx-compiler decode nat eqs) sxn-case)
		(prefix (only (bootstrap sx-compiler export bk src) F) bootstrap/sx-compiler/export/bk/src:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/srcw"))
		(import-unit F bootstrap/sx-compiler/export/bk/src:F)
		(define (c . xs) (λ (env) (apply sxn-case (append (cons env xs) (list '(bool_and cv_eq c_src_tyEq) #t)))))
		(define (is X s) (list 'wceq (list 'sx_head X) (list s)))
		(define (isnt X s) (list 'wn (is X s)))
		# the key is a conjunction of 2 facts, each given or refuted (both are evaluated): Hit both, MissK the others
		(define (search f s args p1 n1 p2 n2)
			(define (n x) (string->symbol (string-append "sxf_" s x)))
			(define pre (append (map (λ (a) (list 'ws_isSet a)) args) (list '(sx_sized L) (isnt 'L 'sym_nil))))
			(define next (cons f (cons '(sx_arg2 L) (cdr args))))
			(list
				(c (n "Nil") f args (append (map (λ (a) (list 'ws_isSet a)) args) (list '(sx_sized L) (is 'L 'sym_nil))) '(sx_False))
				(c (n "Hit") f args (append pre (list p1 p2)) '(sx_True))
				(c (n "Miss1") f args (append pre (list p1 n2)) next)
				(c (n "Miss2") f args (append pre (list n1 p2)) next)
				(c (n "Miss3") f args (append pre (list n1 n2)) next)))
		(define bv '(sx_arg1 (sx_arg1 L)))
		(define bs '(sx_arg2 (sx_arg1 L)))
		(define ix (list 'c_idx_eq bv 'H))
		(define (eq a b) (list 'wceq a b))
		(define cases
			(append
				(search 'c_src_blockAt__at_cv_eq "blkAt" '(L V S) (eq bv 'V) (list 'wn (eq bv 'V)) (eq bs 'S) (list 'wn (eq bs 'S)))
				(search 'c_src_tableAt "tabAt" '(L H E) (eq ix '(sx_True)) (list 'wn (eq (list 'sx_head ix) '(sym_True))) (eq bs 'E) (list 'wn (eq bs 'E)))))
		(generate F (λ (env m) (map (λ (c) (c env)) cases)))))
