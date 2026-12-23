(define-library (model wasm wasm32 example entry)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-refl w32ex-transport w32ex-equal w32ex-nset)
		(only (model wasm wasm32 example program) w32ex-fields w32ex-programEq w32ex-fset w32ex-resultSet w32ex-exportSet)
		(only (model wasm wasm32 example edge) w32ex-querySet w32ex-runSet w32ex-step)
		(prefix (only (model wasm wasm32 example edge) F) edge:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/entry"))
		(import-unit F edge:F)
		(define F (congr-lemmas F '((w32_funcLabel 1 #f) (w32_run 6 #f) (w32_zeros 1 #f)
			(w32_enterFunc 6 #t) (w32_invoke 7 #t) (w32_bootInvoke 6 #t) (w32_bootDataStep 6 #t))))
		(define z w32ex-zero-set)
		(define zero (w32ex-refl 'mz))
		(define (idx n) (w32ex-at 6 n))
		(theorem F w32ex_zeros () #"w32_zeros mz = mz"
			'(!! ax_gen t @ ibii
				(Lsyl (!! eex i @ !! eex v @ Lsyl (!! eex w @ Lsyl (absurd bytes_emptyAt) anl) anr) (bi1i relationBit))
				(absurd mNoBits)))
		(theorem F w32ex_entry ((M I G C class) (code #"xSet C")
				(at #"w32_funcAt M I (w32_defined mz mz C) (w32_sig mz (bytes_one u20))"))
			#"w32_enterFunc M I mz G w32_afterRequest (w32ex_run G C mz)"
			(with-dummies (m n)
				`(ax_mp tru ,(w32ex-puts `((f ,(w32ex-fset 'code)) (p ,z) (w ,w32ex-resultSet) (j ,z))
					(w32ex-ands
						(w32ex-transport 'congr_w32_funcAt 'at (w32ex-refl 'M) (w32ex-refl 'I)
							(w32ex-at 4 1) (w32ex-pairEq (w32ex-at 4 2) 'anlr))
						(w32ex-transport 'congr_w32_typed 'w32ex_emptyTyped zero (w32ex-at 4 2))
						`(orld @ !! xPut l ,z @ !! xPut c code @ iand
							(mEqTrd ,(idx 1) (opsSym ,(w32ex-equal 'congr_w32_defined (idx 4) 'anlr 'anr)))
							(opsSym ,(w32ex-equal 'congr_w32_run (w32ex-refl 'G) 'anr zero
								'(mEqTrd (sylc ws_appEq (La1i (! mEqId mz)) (mEqTrd (Lsyl congr_w32_zeros anlr) (La1i w32ex_zeros)))
									(La1i (ws_appEmptyL (! seq_emptySeq seq_univ))))
								`(Lsyl seq_oneCong (Lsyl congr_w32_funcLabel ,(idx 3))) (w32ex-refl 'w32_afterRequest)))))))))
		(theorem F pub w32ex_invoke ((M I G C H class) (g #"xSet G") (c #"xSet C")
				(at #"w32_funcAt M I (w32_defined mz mz C) (w32_sig mz (bytes_one u20))")
				(flag #"H = mz \/ H = u1"))
			#"w32_invoke M I mz G w32_afterRequest H (w32ex_run G C mz)"
			(with-dummies (i y)
				`(iani flag @ ax_mp tru @ !! xPut s ,(w32ex-runSet 'g 'c z) @ iand
					,(w32ex-transport 'congr_w32_enterFunc '(w32ex_entry c at) (w32ex-refl 'M) (w32ex-refl 'I)
						zero (w32ex-refl 'G) (w32ex-refl 'w32_afterRequest) 'anr)
					(orld (opsSym anr)))))
		(theorem F w32ex_bootInvoke ((M S C class) (store #"xSet S") (code #"xSet C")
				(at #"w32_funcAt M mz (w32_defined mz mz C) (w32_sig mz (bytes_one u20))"))
			#"w32_bootInvoke M (bytes_one (w32_export mz mz mz)) mz w32ex_query S (w32ex_run S C mz)"
			(with-dummies (f)
				`(ax_mp tru @ !! xPut r ,w32ex-exportSet @ iand
					,(w32ex-transport 'congr_w32_resolveRequest 'w32ex_resolve
						(w32ex-refl '(bytes_one (w32_export mz mz mz))) (w32ex-refl 'w32ex_query) 'anr)
					(orrd @ iand ,zero @ orrd @ !! xPut i ,z @ !! xPut a ,z @ iand
						(mEqTrd ,(w32ex-at 3 1) (opsSym ,(w32ex-pairEq zero 'anlr 'anr)))
						,(w32ex-transport 'congr_w32_invoke '(w32ex_invoke store code at (orr mEqId))
							(w32ex-refl 'M) 'anlr 'anr (w32ex-refl 'S) (w32ex-refl 'w32_afterRequest)
							(w32ex-refl 'u1) (w32ex-refl '(w32ex_run S C mz)))))))
		(define prog (w32ex-refl '(w32ex_program F T D G E)))
		(theorem F w32ex_dataEntry ((F T D G E S C class)
				(f #"xSet F") (t #"xSet T") (d #"xSet D") (g #"xSet G") (e #"xSet E")
				(store #"xSet S") (code #"xSet C") (at #"w32_hasAt F mz (w32_defined mz mz C)"))
			#"w32_bootDataStep (w32ex_program F T D G E) w32ex_query S mz mz (w32ex_run S C mz)"
			(with-dummies (b i n h c)
				`(orl @ ax_mp tru ,(w32ex-puts (w32ex-fields 'f 't 'd 'g 'e)
					(w32ex-ands zero zero (w32ex-programEq 9)
						(w32ex-transport 'congr_w32_bootInvoke '(w32ex_bootInvoke store code (w32ex_lookup f t d g e code at))
							prog (w32ex-at 9 8) 'anr (w32ex-refl 'w32ex_query) (w32ex-refl 'S) (w32ex-refl '(w32ex_run S C mz))))))))
		(theorem F pub w32ex_enter ((F T D G E S C class)
				(f #"xSet F") (t #"xSet T") (d #"xSet D") (g #"xSet G") (e #"xSet E")
				(store #"xSet S") (code #"xSet C") (at #"w32_hasAt F mz (w32_defined mz mz C)"))
			#"w32_step (w32ex_program F T D G E) mz (w32ex_data S) mz (w32ex_run S C mz)"
			(with-dummies (y f1 t1 m v l x a)
				(w32ex-step 8 `(xPairNe ,(w32ex-nset 2))
					`(ax_mp tru @ !! xPut q ,w32ex-querySet @ !! xPut gs store @ orrd @ !! xPut dt ,z @ iand
						(opsSym ,(w32ex-pairEq (w32ex-refl 'u2) (w32ex-at 3 1) (w32ex-refl 'u1) 'anlr 'anr))
						,(w32ex-transport 'congr_w32_bootDataStep '(w32ex_dataEntry f t d g e store code at)
							prog (w32ex-at 3 1) 'anlr 'anr zero (w32ex-refl '(w32ex_run S C mz)))))))))
