(define-library (model wasm wasm32 example program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set w32ex-all)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-refl w32ex-transport w32ex-equal w32ex-nset)
		(prefix (only (model wasm wasm32 example body) F) body:))
	(export F w32ex-fields w32ex-programEq w32ex-fset w32ex-resultSet w32ex-sigSet w32ex-exportSet)
	(begin
		(define F (unit "model/wasm/wasm32/example/program"))
		(import-unit F body:F)
		(def F w32ex_program ((F T D G E class)) class
			#"w32_module (bytes_one (w32_sig mz (bytes_one u20))) F T D G E mz (bytes_one (w32_export mz mz mz)) mz")
		(def F w32ex_single ((C P class)) class
			#"w32ex_program (bytes_one (w32_defined mz mz C)) mz (w32_limits P P) mz mz")
		(define F (congr-lemmas F '((w32_sig 2 #f) (w32_defined 3 #f) (w32_export 3 #f)
			(w32_funcType 2 #t) (w32_funcAt 4 #t) (w32_typed 2 #t) (w32_resolveRequest 3 #t))))
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define zero (w32ex-refl 'mz))
		(define w32ex-resultSet `(xOneSet ,(w32ex-nset 32)))
		(define w32ex-sigSet (w32ex-pairs z w32ex-resultSet))
		(define w32ex-exportSet (w32ex-pairs z z z))
		(define (w32ex-fset c) (w32ex-pairs one z z c))
		(define (w32ex-fields f t d g e)
			`((y (xOneSet ,w32ex-sigSet)) (fs ,f) (tb ,t) (m ,d) (gl ,g) (el ,e) (dt ,z) (x (xOneSet ,w32ex-exportSet)) (s ,z)))
		(define (w32ex-programEq n)
			`(opsSym ,(apply w32ex-pairEq (map (lambda (i) (w32ex-at n i)) (iota 1 1 10)))))
		(define fields (w32ex-fields 'f 't 'd 'g 'e))
		(theorem F pub w32ex_emptyTyped () #"w32_typed mz mz"
			(with-dummies (x)
				`(ax_mp tru @ !! xPut n ,z @ iand
					(iand (mpbird (Lsyl seq_lenCong anr) (La1i (! seq_emptySeq seq_univ)))
						(mpbird (Lsyl seq_lenCong anr) (La1i (! seq_emptySeq seq_univ))))
					,(w32ex-all '(i v w) '(La1i (Lsyl (absurd bytes_emptyAt) anl))))))
		(theorem F pub w32ex_resolve ()
			#"w32_resolveRequest (bytes_one (w32_export mz mz mz)) (w32_exportRequest mz mz) (w32_request mz mz)"
			(let ((n (w32ex-at 4 1)) (a (w32ex-at 4 2)) (i (w32ex-at 4 3)))
				`(orr @ ax_mp tru ,(w32ex-puts `((n ,z) (a ,z) (i ,z) (j ,z))
					(w32ex-ands `(opsSym ,(w32ex-pairEq zero n a))
						(w32ex-transport 'congr_w32_hasAt `(w32ex_atZero ,w32ex-exportSet)
							(w32ex-refl '(bytes_one (w32_export mz mz mz))) 'anr (w32ex-pairEq n zero i))
						`(opsSym ,(w32ex-pairEq zero i a)))))))
		(theorem F w32ex_definedType ((C class) (c #"xSet C")) #"w32_funcType (w32_defined mz mz C) mz"
			(with-dummies (m n) `(orr @ ax_mp tru @ !! xPut l ,z @ !! xPut k c @ opsSym
				,(w32ex-pairEq (w32ex-refl 'u1) zero 'anlr 'anr))))
		(theorem F pub w32ex_lookup ((F T D G E I C class)
				(f #"xSet F") (t #"xSet T") (d #"xSet D") (g #"xSet G") (e #"xSet E")
				(c #"xSet C") (at #"w32_hasAt F I (w32_defined mz mz C)"))
			#"w32_funcAt (w32ex_program F T D G E) I (w32_defined mz mz C) (w32_sig mz (bytes_one u20))"
			(let ((fn (w32ex-refl '(w32_defined mz mz C))))
				`(ax_mp tru ,(w32ex-puts (append fields `((j ,z)))
					`(iand ,(w32ex-programEq 10)
						,(w32ex-ands
							(w32ex-transport 'congr_w32_hasAt 'at (w32ex-at 10 2) (w32ex-refl 'I) fn)
							(w32ex-transport 'congr_w32_funcType '(w32ex_definedType c) fn 'anr)
							(w32ex-transport 'congr_w32_hasAt `(w32ex_atZero ,w32ex-sigSet)
								(w32ex-at 10 1) 'anr (w32ex-refl '(w32_sig mz (bytes_one u20))))))))))
		(theorem F pub w32ex_request ((F T D G E C class)
				(f #"xSet F") (t #"xSet T") (d #"xSet D") (g #"xSet G") (e #"xSet E")
				(c #"xSet C") (at #"w32_hasAt F mz (w32_defined mz mz C)"))
			#"w32_requestOk (w32ex_program F T D G E) (w32_exportRequest mz mz)"
			(let ((i (w32ex-at 15 11)) (a (w32ex-at 15 12)) (v (w32ex-at 15 13)) (p (w32ex-at 15 14)))
				`(ax_mp tru ,(w32ex-puts (append fields `((r ,w32ex-exportSet)))
					(w32ex-ands (w32ex-programEq 10)
						(w32ex-transport 'congr_w32_resolveRequest 'w32ex_resolve
							(w32ex-at 10 8) (w32ex-refl '(w32_exportRequest mz mz)) 'anr)
						`(orrd ,(w32ex-puts `((i ,z) (a ,z) (v ,(w32ex-fset 'c)) (p ,z) (w ,w32ex-resultSet))
							(w32ex-ands
								`(mEqTrd ,(w32ex-at 15 10) (opsSym ,(w32ex-pairEq zero i a)))
								(w32ex-transport 'congr_w32_funcAt '(w32ex_lookup f t d g e c at)
									(w32ex-refl '(w32ex_program F T D G E)) i v (w32ex-pairEq p 'anr))
								(w32ex-transport 'congr_w32_typed 'w32ex_emptyTyped a p)))))))))
		(theorem F pub w32ex_memory ((C P class) (c #"xSet C")) #"w32_memLimits (w32ex_single C P) P P"
			(let ((eq (lambda (i) (if (= i 4) (w32ex-refl '(w32_limits P P)) (w32ex-at 8 (if (< i 4) i (- i 1)))))))
				`(ax_mp tru ,(w32ex-puts (filter (lambda (w) (not (eq? (car w) 'm)))
					(w32ex-fields `(xOneSet ,(w32ex-fset 'c)) z #f z z))
					`(opsSym ,(apply w32ex-pairEq (map eq (iota 1 1 10))))))))
		(theorem F w32ex_notImport ((F I A B J C class) (P wff))
			#"F = bytes_one (w32_defined mz mz C) -> w32_hasAt F I (w32_import A B J) -> P"
			`(Lcom12 @ !! eex k @ !! eex b @ exp @ xTag ,z ,one
				(xLtNe pZeroNat (mpbir (ordLtCongR Tb10) (ordLtSuccSelf pZeroNat)))
				(Lsyl anlr anl) (Lsyl anr (Lsyl (bi1i bytes_oneAt) (mpbid (Lsyl seq_edgeCong anr) (Lsyl anr anl))))))
		(theorem F pub w32ex_singleLinked ((C P class) (c #"xSet C") (p #"pNat P")) #"w32_linked (w32ex_single C P) mz"
			(with-dummies (v)
				`(ax_mp tru ,(w32ex-puts (w32ex-fields `(xOneSet ,(w32ex-fset 'c)) z '(xSetP (xSetN p) (xSetN p)) z z)
					`(iand ,(w32ex-programEq 9) ,(w32ex-all '(i a b j) `(Lsyl w32ex_notImport ,(w32ex-at 9 2))))))))))
