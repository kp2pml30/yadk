# Transpiled once from R3.4a/decls.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a decls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a tmpl) F) R3.4a/tmpl:)
		(prefix (only (R3.4a dataOk) F) R3.4a/dataOk:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.3 a64 sem) bkM-lt)
		(only (R3.4a dataD) r34d-nat)
		(only (R3.4a dataOk) r34o-ev r34o-row))
	(export F r34c-lt9 r34c-decl r34c-all r34c-app r34c-exps)
	(begin
		(define F (unit "R3.4a/decls"))
		(import-unit F R3.4a/tmpl:F)
		(import-unit F R3.4a/dataOk:F)
		(define (r34c-lt9 k)
			(list 'mpbir (list 'word_ltCongL (r34o-ev k))
				(list 'mpbir (list 'ordLtCongR (r34o-ev 9)) (bkM-lt k 9))))
		(define (r34c-decl k)
			(list '!! 'opsUseNat 'r9 (list 'La1i (r34d-nat k))
				(list 'Lsyl '(!! iex r9)
					(list 'iand
						(list 'iand 'anrl
							(list 'mpbird '(Lsyl word_ltCongL anrr)
								(list 'mpbird '(Lsyl ordLtCongR (sylc r34_nt anll anlr)) (list 'La1i (r34c-lt9 k)))))
						(list 'Lsyl 'anl (list 'bkS_Tsyl3 (r34o-row k) 'anll 'anlr 'anrr))))))
		(define (r34c-all k) (if (= k 0) (r34c-decl 0) (list 'iand (r34c-all (- k 1)) (r34c-decl k))))
		(define r34c-app
			(mm1-fix-variadic
				(lambda (r34c-app %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(define (r34c-exps n h) (if (< n 2) h (r34c-exps (- n 1) (list 'exp h))))
		# The invocation data declare the 9 frontend tables with their element types
		(theorem F pub r34_declsOk ((M Args B K class))
			#"pNat K -> pNat (ws_len Args) -> r34_decls (r34_data M Args B K)"
			(list 'exp (r34c-all 8)))
		# Function 0 of a valid module has at most one parameter
		(theorem F pub r34_arity ((M class)) #"ws_valid M -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz)"
			'(Lsyl fg_sigLen @ Lsyl anr @ Lsyl anl @ Lsyl anl @ Lsyl anl @ sylc fg_validFn Lid fg_validF0))
		# The source fragment of an invocation is accepted: blocks, data and declarations together
		(theorem F pub r34_src ((M H Args B K class))
			#"ws_valid M -> fg_deep M H -> r34_imms M -> fg_stk (ws_params (fe_fn M mz)) Args -> pNat K -> paLT K u20 -> ws_w64 B -> bk_src (r34_blocks M) (r34_data M Args B K)"
			(r34c-exps 7
				(r34c-app 'r34_srcOk 'an6l '(Lsyl anr an5l) '(Lsyl anr an4l)
					(r34c-app 'r34_dataOk 'an6l '(Lsyl anr an5l) '(Lsyl anr an3l) '(Lsyl r34_arity an6l)
						'(Lsyl anr anll) 'anlr 'anr)
					'(sylc r34_declsOk (Lsyl anr anll) (Lsyl r34_spNat (Lsyl anr an3l))))))))
