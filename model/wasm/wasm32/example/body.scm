(define-library (model wasm wasm32 example body)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(prefix (only (model wasm wasm32 example cert) F) cert:))
	(export F w32ex-pairs w32ex-refl w32ex-equal w32ex-transport w32ex-nset w32ex-pairEq)
	(begin
		(define F (unit "model/wasm/wasm32/example/body"))
		(import-unit F cert:F)

		# Record fields nest to the right, as do the equalities expected by congr-lemmas.
		(define (right f xs) (if (null? (cdr xs)) (car xs) (f (car xs) (right f (cdr xs)))))
		(define (w32ex-pairs . xs) (right (lambda (a b) `(xSetP ,a ,b)) xs))
		(define (w32ex-pairEq . xs) (right (lambda (a b) `(sylc xPairEq ,a ,b)) xs))
		(define (w32ex-nset n) `(xSetN ,(lia-nat n)))
		(define (w32ex-refl c) `(La1i (! mEqId ,c)))
		(define (w32ex-equal cong . es)
			`(Lsyl ,cong ,(right (lambda (a b) `(iand ,a ,b)) es)))
		(define (w32ex-transport cong fact . es)
			`(mpbird ,(apply w32ex-equal (cons cong es)) (La1i ,fact)))

		(def F w32ex_rows ((M L R W class) (dummy i j set)) wff
			#"A. i A. j (bytes_at W i j -> w32_rowOk M L R W i j)")
		(define F (congr-lemmas F '((w32ex_rows 4 #t))))
		(theorem F pub w32ex_bodyI ((M C W K class)
				(rw #"w32_widths (bytes_one u20)") (v #"w32_vec W") (k #"pNat K")
				(root #"w32_hasAt W K (w32_jdg (bytes_one (bytes_one u20)) C mz (bytes_one u20))")
				(rows #"w32ex_rows M mz (bytes_one u20) W"))
			#"w32_bodyOk M mz (bytes_one u20) mz C"
			(let* ((t (w32ex-nset 32)) (z w32ex-zero-set)
					(w (w32ex-at 3 1)) (r (w32ex-at 3 2)) (l 'anr) (ri (w32ex-at 4 2)))
				(with-dummies (j) `(iani (iani (iani w32ex_emptyWidths rw) w32ex_emptyWidths) @ ax_mp tru
					,(w32ex-puts `((w (ws_seqSet v)) (r (xOneSet ,t)) (l ,z))
						(w32ex-ands
							`(mEqTrd ,r (La1i (Teqcom (w32ex_revOne ,t))))
							`(mEqTrd ,l (La1i (Teqcom (ws_appEmptyR (! seq_emptySeq seq_univ)))))
							(w32ex-transport 'w32ex_vecEq 'v w)
							`(!! xPut i (xSetN k)
								,(w32ex-transport 'congr_w32_hasAt 'root (w32ex-at 4 1) 'anr
									(w32ex-equal 'congr_w32_jdg (w32ex-equal 'congr_bytes_one ri)
										(w32ex-refl 'C) (w32ex-refl 'mz) ri)))
							(w32ex-transport 'congr_w32ex_rows 'rows (w32ex-refl 'M) l r w)))))))
		(theorem F pub w32ex_next ((W H B C U K Z C2 A class)
				(c #"seq_drop C u1 = C2") (a #"w32_cat U K = A") (p #"w32_prior W H B C2 A Z"))
			#"w32_prior W H B (seq_drop C u1) (w32_cat U K) Z"
			'(mpbir (congr_w32_prior (iani mEqId (iani mEqId (iani mEqId (iani c (iani a mEqId)))))) p))))
