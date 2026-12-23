(define-library (model wasm wasm32 example boot)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-refl w32ex-transport w32ex-equal w32ex-nset)
		(only (model wasm wasm32 example program) w32ex-fields w32ex-programEq w32ex-fset)
		(only (model wasm wasm32 example edge) w32ex-querySet w32ex-step)
		(prefix (only (model wasm wasm32 example entry) F) entry:)
		(prefix (only (model wasm wasm32 example admit) F) admit:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/boot"))
		(import-unit F entry:F)
		(import-unit F admit:F)
		(define F (congr-lemmas F '((w32_allocStore 2 #t))))
		(define z w32ex-zero-set)
		(define zero (w32ex-refl 'mz))
		(define live `(xPairNe ,(w32ex-nset 2)))
		(define (idx i) (w32ex-at 11 i))
		(theorem F w32ex_repEq ((N M class)) #"N = M -> seq_rep mz N = seq_rep mz M"
			'(!! mAbsCond x @ !! exeqd y @ !! exeqd z @ aneq2d @ aneq1d @ aneq2d ordLtCongR))
		(theorem F pub w32ex_alloc ((C P B class) (c #"xSet C") (lim #"w32_limitsOk P P")
				(b #"xSet B") (size #"B = seq_rep mz (pMul P u10000)"))
			#"w32_allocStore (w32ex_single C P) (w32_store B mz mz)"
			(let* ((ps '(xSetN (ax_mp lim (Lsyl anl anll))))
					(fields (w32ex-fields `(xOneSet ,(w32ex-fset 'c)) z `(xSetP ,ps ,ps) z z)))
				(with-dummies (n)
					`(ax_mp tru ,(w32ex-puts (append fields `((mem b) (r ,z)))
						(w32ex-ands (w32ex-programEq 11) `(opsSym ,(w32ex-pairEq 'anlr 'anr (idx 5)))
							`(orrd @ !! xPut l ,ps @ !! xPut h ,ps @ iand
								(iand (mEqTrd ,(w32ex-at 13 4) (opsSym (sylc xPairEq anlr anr)))
									,(w32ex-transport 'congr_w32_limitsOk 'lim 'anlr 'anr))
								(mEqTrd (mEqTrd ,(w32ex-at 13 10) (La1i size)) (opsSym (Lsyl w32ex_repEq (Lsyl Tmuleq1 anlr)))))
							`(orld (iand ,(idx 3) anr))))))))
		(theorem F pub w32ex_begin ((F T D G E S class)
				(f #"xSet F") (t #"xSet T") (d #"xSet D") (g #"xSet G") (e #"xSet E")
				(store #"xSet S") (alloc #"w32_allocStore (w32ex_program F T D G E) S"))
			#"w32_step (w32ex_program F T D G E) mz w32ex_initial mz (w32ex_elements S E)"
			(with-dummies ()
				(w32ex-step 8 live
					`(ax_mp tru @ !! xPut q ,w32ex-querySet @ !! xPut gs store @ orld @ orld
						,(w32ex-ands `(opsSym ,(w32ex-pairEq (w32ex-refl 'u2) 'anlr zero)) zero
							(w32ex-transport 'congr_w32_allocStore 'alloc (w32ex-refl '(w32ex_program F T D G E)) 'anr)
							(w32ex-puts (w32ex-fields 'f 't 'd 'g 'e)
								`(iand (opsSym ,(apply w32ex-pairEq (map idx (iota 3 1 12)))) (opsSym ,(w32ex-pairEq
									(w32ex-refl 'u2) (idx 1) zero (idx 2) (idx 8) (idx 9))))))))))
		(theorem F pub w32ex_advance ((M S class) (store #"xSet S"))
			#"w32_step M mz (w32ex_elements S mz) mz (w32ex_data S)"
			(let ((q (w32ex-at 4 1)) (g (w32ex-at 4 2)))
				(with-dummies (y f t m v x a b i n c t2 v2)
					(w32ex-step 8 live
						`(ax_mp tru @ !! xPut q ,w32ex-querySet @ !! xPut gs store @ orld @ orrd
							@ !! xPut l ,z @ !! xPut d ,z @ iand
							(opsSym ,(w32ex-pairEq (w32ex-refl 'u2) q zero g 'anlr 'anr))
							(orld @ iand (iand anlr ,zero) (opsSym ,(w32ex-pairEq (w32ex-refl 'u2) q (w32ex-refl 'u1) g 'anr))))))))))
