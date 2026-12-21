(define-library (R3.1.3 top decls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top tmpl) F) R3.1.3/top/tmpl:)
		(prefix (only (R3.1.3 top heap) F) R3.1.3/top/heap:)
		(only (logic zf logic) foldl)
		(only (model amd64 mem sem) bkM-lt)
		(only (R3.1.3 top dataD) r34d-nat)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE)
		(only (R3.1.3 top dataOk) r34o-ev r34o-row))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/decls"))
		(import-unit F R3.1.3/top/tmpl:F)
		(import-unit F R3.1.3/top/heap:F)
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
		(theorem F r34c_tabs ((M Args B K class)) #"pNat K -> pNat (ws_len Args) -> r34_decls (r34_tabs M Args B K)"
			(list 'exp (r34c-all 8)))
		(theorem F r34c_declsCong ((D E class)) #"D = E -> (r34_decls D <-> r34_decls E)" (proof (by cong)))
		# The invocation data declare the 9 tables and the heap of the frontend
		(theorem F pub r34_declsOk ((M Args B K class))
			#"ws_valid M -> pNat K -> pNat (ws_len Args) -> tm_declared (r34_data M Args B K)"
			(with-dummies () '(exp @ exp @ iand (mpbird (Lsyl r34c_declsCong (Lsyl anl (Lsyl r34m_D Lid))) (sylc r34c_tabs anlr anr))
				(!! opsUseNat r (La1i pZeroNat) @ Lsyl (!! iex r) @ iand
					(iand anrl (mpbird (Lsyl ordLtCongR (Lsyl anl (Lsyl anl (Lsyl anr (Lsyl r34m_D anl))))) (mpbird (Lsyl word_ltCongL anrr) (La1i (ordLtSuccSelf pZeroNat)))))
					(mEqTrd (Lsyl p4cL_handleCong anrr) (Lsyl anl (Lsyl anlr (Lsyl anr (Lsyl r34m_D anl)))))))))
		# Function 0 of a valid module has at most one parameter
		(theorem F pub r34_arity ((M class)) #"ws_valid M -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz)"
			'(Lsyl fg_sigLen @ Lsyl anr @ Lsyl anl @ Lsyl anl @ Lsyl anl @ sylc fg_validFn Lid fg_validF0))
		# The source fragment of an invocation is accepted: blocks, data and declarations together
		(theorem F pub r34_src ((M H Args B K class))
			#"ws_valid M -> fg_deep M H -> r34_imms M -> fg_stk (ws_params (fe_fn M mz)) Args -> pNat K -> paLT K u20 -> ws_w64 B -> p4c_src (r34_blocks M) (r34_data M Args B K)"
			(let*
				((g (λ (i) (bkA 7 i)))
					(app (λ (f . hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(Lsyl ,f ,(car hs)) (cdr hs)))))
				(bkE 7 (app 'r34_srcOk (g 1) (g 2) (g 3) (app 'r34_dataOkC (g 1) (g 2) (g 4) `(Lsyl r34_arity ,(g 1)) (g 5) (g 6) (g 7))
					(app 'r34_declsOk (g 1) (g 5) `(Lsyl r34_spNat ,(g 4)))))))))
