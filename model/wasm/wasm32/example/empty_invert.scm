(define-library (model wasm wasm32 example empty_invert)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example small) w32ex-up w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-refl w32ex-equal w32ex-nset)
		(only (model wasm wasm32 example program) w32ex-fields w32ex-fset w32ex-resultSet)
		(prefix (only (model wasm wasm32 example admit) F) admit:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/empty_invert"))
		(import-unit F admit:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define (fst p) `(Lsyl anl ,p))
		(define (snd p) `(Lsyl anr ,p))
		(define (elim names p) (foldr (lambda (x q) `(!! eex ,x ,q)) p names))
		(define (under names p) (foldr (lambda (x q) `(!! opsElim ,x ,q)) p names))
		# Both section checks bind i and f; specialize them at fresh entry witnesses.
		# The first conjunct of the record obligation is the only one that mentions f.
		(define (specialize section index fields tail p)
			(let* ((eq 'bEqSet1)
					(row (foldr (lambda (x q) `(!! exeqd ,x ,q))
						(fold (lambda (q _) `(aneq1d ,q)) eq tail) fields)))
				`(Lsyl (!! get f @ bi1d @ imeqd (! edgeR f v ,index ,section) ,row)
					(Lsyl (!! get i @ bi1d @ !! aleqd f @ imeq1d (! edgeL i ,index f ,section)) ,p))))

		# Project the two concrete vectors; the remaining module fields impose no assumptions.
		(theorem F w32ex_invFields ((y fs tb m gl el dt x s set))
			#"w32ex_single mz mz = w32_module y fs tb m gl el dt x s -> y = bytes_one (w32_sig mz (bytes_one u20)) /\ fs = bytes_one (w32_defined mz mz mz)"
			(let* ((fields (map cadr (w32ex-fields `(xOneSet ,(w32ex-fset z)) z `(xSetP ,z ,z) z z)))
					(other (map (lambda (_) 'xSetS) fields))
					(inject (lambda (a b p)
						`(xInjD ,(car a) ,(apply w32ex-pairs (cdr a)) ,(car b) ,(apply w32ex-pairs (cdr b)) ,p)))
					(first (inject fields other 'Lid))
					(second (inject (cdr fields) (cdr other) (snd first))))
				`(iand (opsSym ,(fst first)) (opsSym ,(fst second)))))

		(theorem F w32ex_invSig ((J class) (p r set))
			#"w32_hasAt (bytes_one (w32_sig mz (bytes_one u20))) J (w32_sig p r) -> p = mz /\ r = bytes_one u20"
			`(!! eex k @ !! eex v @ xInjD (! xSetS p) (! xSetS r) ,z ,w32ex-resultSet
				(sylc Teqtr3 anlr (Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)))))
		(theorem F w32ex_invLocals ((j l c set))
			#"w32_defined j l c = w32_defined mz mz mz -> l = mz /\ c = mz"
			(let* ((s `(xSetP ,z ,z)) (v '(xSetP (! xSetS l) (! xSetS c)))
					(t (snd `(xInjD (! xSetS j) ,v ,z ,s
						,(snd `(xInjD ,one (xSetP (! xSetS j) ,v) ,one (xSetP ,z ,s) Lid))))))
				`(xInjD (! xSetS l) (! xSetS c) ,z ,z ,t)))

		# In the import case, the same row would have distinct record tags.
		(theorem F w32ex_invImport ((f set) (P wff) (bound m n j y set))
			#"f = w32_defined mz mz mz -> (E. m E. n E. j E. y (f = w32_import m n j /\ yb_bits u20 j /\ w32_hasAt (bytes_one (w32_sig mz (bytes_one u20))) j y)) -> P"
			(under '(m n j y)
				`(exp @ xTag ,z ,one
					(xLtNe pZeroNat (mpbir (ordLtCongR Tb10) (ordLtSuccSelf pZeroNat))) (Lsyl anll anr) anl)))
		(theorem F w32ex_invDef ((f set) (bound j p r l c set))
			#"f = w32_defined mz mz mz -> (E. j E. p E. r E. l E. c (f = w32_defined j l c /\ yb_bits u20 j /\ w32_hasAt (bytes_one (w32_sig mz (bytes_one u20))) j (w32_sig p r) /\ w32_bodyOk (w32ex_single mz mz) p r l c)) -> w32_bodyOk (w32ex_single mz mz) mz (bytes_one u20) mz mz"
			(let ((sig '(Lsyl w32ex_invSig (Lsyl anlr anr)))
					(lc '(Lsyl w32ex_invLocals (sylc Teqtr3 (Lsyl an3l anr) anl))))
				(under '(j p r l c)
					`(exp @ mpbid ,(w32ex-equal 'congr_w32_bodyOk
						(w32ex-refl '(w32ex_single mz mz)) (fst sig) (snd sig) (fst lc) (snd lc))
						(Lsyl anr anr)))))

		# Transport the known singleton entry across the arbitrary section split.
		(theorem F w32ex_invFuncs ((bound a b i f m n j y p r l c set))
			#"w32_funcsOk (w32ex_single mz mz) (bytes_one (w32_sig mz (bytes_one u20))) (bytes_one (w32_defined mz mz mz)) -> w32_bodyOk (w32ex_single mz mz) mz (bytes_one u20) mz mz"
			(let* ((g '(Lsyl anl anl))
					(at `(mpbid (Lsyl seq_edgeCong (Lsyl ,(w32ex-up 4) anl)) anrr))
					(left (specialize 'a 'h '(m n j y) '(bits lookup) `(Lsyl anlr ,g)))
					(right (specialize 'b 'k '(j p r l c) '(bits lookup body) `(Lsyl anr ,g))))
				`(!! eex a @ !! eex b @ Lmpd (La1i (w32ex_atZero ,(w32ex-fset z)))
					@ !! opsElim h @ !! opsElim v @ exp @ !! bytes_catCases k ,at
					(sylc (!! w32ex_invImport m n j y) (Lsyl anr (Lsyl anrl anl)) (Lmpd anr ,left))
					(sylc (!! w32ex_invDef j p r l c) (Lsyl anr (Lsyl anrl anl)) (Lmpd anrl ,right)))))

		(theorem F pub w32ex_singleBodyRequired ()
			#"wasm32_valid (w32ex_single mz mz) -> w32_bodyOk (w32ex_single mz mz) mz (bytes_one u20) mz mz"
			(let* ((first-four (w32ex-up 6))
					(fields `(Lsyl w32ex_invFields (Lsyl ,(w32ex-up 3) ,first-four)))
					(fs (snd first-four)))
				(with-dummies (ti tv)
					(elim '(y fs tb m gl el dt x s)
						`(Lsyl (!! w32ex_invFuncs a b i0 f0 m0 n j y0 p r l c)
							@ mpbid ,(w32ex-equal 'congr_w32_funcsOk (w32ex-refl '(w32ex_single mz mz)) (fst fields) (snd fields)) ,fs)))))))
