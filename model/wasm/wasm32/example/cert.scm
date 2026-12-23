(define-library (model wasm wasm32 example cert)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic nat peano logic cong) F) cong:)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-nat)
		(prefix (only (model wasm wasm32 example vec) F) vec:))
	(export F w32ex-rows)
	(begin
		(define F (unit "model/wasm/wasm32/example/cert"))
		(import-unit F vec:F)
		(import-unit F cong:F)
		(define F (congr-lemmas F '((pr 2 #f) (bytes_one 1 #f) (seq_drop 2 #f)
			(w32_hasAt 3 #t) (w32_jdg 4 #f) (w32_prior 6 #t) (w32_frameOk 6 #t) (w32_cat 2 #f) (w32_pop 3 #t) (w32_effect 6 #t)
			(w32_structured 8 #t) (w32_suffixOk 10 #t) (w32_rowOk 6 #t))))

		(define (lift h) `(La1i ,h))
		(define (fst p) `(Lsyl anl ,p))
		(define (snd p) `(Lsyl anr ,p))
		(define (pair-eq a b) `(sylc xPairEq ,a ,b))
		(define (refl c) `(La1i (! mEqId ,c)))
		(define (eq-pred congr equalities fact)
			`(mpbird (Lsyl ,congr ,(foldr (lambda (e p) (if p `(iand ,e ,p) e)) #false equalities)) ,fact))

		(theorem F pub w32ex_subRefl ((A class)) #"w32_stack A -> w32_sub A A"
			(with-dummies (t)
				(w32ex-ands 'Lid 'Lid (refl '(w32_len A))
					(w32ex-all '(i a b) '(exp @ orrd @ Lsyl (bi2i mSetEq) @ Lmpd (Lsyl anr anr) (sylc seq_unique (Lsyl anl anl) (Lsyl anl anr)))))))
		(theorem F w32ex_emptyStack () #"w32_stack mz"
			'(iani (mpbir (seq_lenCong (ws_lenOf (! seq_emptySeq seq_univ))) (! seq_emptySeq (cab t (or (wceq t mz) (w32_width t)))))
				(mpbir (xBits (iani (! mEqId u20) (ws_lenOf (! seq_emptySeq seq_univ)))) w32ex_bitsZero)))
		(theorem F w32ex_subLeft ((A X Z class)) #"A = X -> (w32_sub A Z <-> w32_sub X Z)"
			(proof (by congr)))

		(theorem F pub w32ex_popAll ((A class) (s #"w32_vec A") (t #"w32_stack A")) #"w32_pop A A mz"
			`(ax_mp tru @ !! xPut p (ws_seqSet s) @ iand
					(iand (mpbird (Lsyl w32ex_subLeft anr) (La1i (w32ex_subRefl t)))
						(La1i w32ex_emptyStack))
					(opsSym (mEqTrd (sylc ws_appEq anr ,(refl 'mz)) (La1i (ws_appEmptyR s))))))
		(theorem F pub w32ex_priorI ((W H B C A Z I class) (n #"pNat I") (l #"paLT I H")
				(at #"w32_hasAt W I (w32_jdg B C A Z)")) #"w32_prior W H B C A Z"
			'(ax_mp tru @ !! xPut j (xSetN n) @ iand
				(iand (mpbird (Lsyl bNatCong anr) (La1i n)) (mpbird (Lsyl word_ltCongL anr) (La1i l)))
				(mpbird (Lsyl congr_w32_hasAt (iand (La1i mEqId) (iand anr (La1i mEqId)))) (La1i at))))

		(theorem F w32ex_vecEq ((A B class)) #"A = B -> (w32_vec A <-> w32_vec B)"
			'(bitrd seq_ofCong (Lsyl seq_lenCong ws_lenEq)))
		(theorem F w32ex_stackEq ((A B class)) #"A = B -> (w32_stack A <-> w32_stack B)"
			(with-dummies (t) '(aneqd (bitrd seq_ofCong (Lsyl seq_lenCong ws_lenEq))
				(Lsyl xBits (iand (La1i (! mEqId u20)) ws_lenEq)))))
		(theorem F w32ex_stackSet ((A class)) #"w32_stack A -> xSet A" (with-dummies (t) '(Lsyl ws_seqSet anl)))
		(theorem F w32ex_branchEq ((M L R W H B C A Z B2 C2 A2 Z2 class) (bound i set))
			#"B = B2 /\ C = C2 /\ A = A2 /\ Z = Z2 -> ((C = mz /\ w32_sub A Z) \/ w32_frameOk W H B C A Z \/ E. i (w32_hasAt C mz i /\ w32_suffixOk M L R W H B i (seq_drop C u1) A Z) <-> (C2 = mz /\ w32_sub A2 Z2) \/ w32_frameOk W H B2 C2 A2 Z2 \/ E. i (w32_hasAt C2 mz i /\ w32_suffixOk M L R W H B2 i (seq_drop C2 u1) A2 Z2))"
			(proof (by congr)))
		(theorem F w32ex_rowI ((M L R W H B C A Z class) (bound i set)
				(b #"w32_vec B") (c #"w32_vec C") (a #"w32_stack A") (z #"w32_stack Z")
				(h #"(C = mz /\ w32_sub A Z) \/ w32_frameOk W H B C A Z \/ E. i (w32_hasAt C mz i /\ w32_suffixOk M L R W H B i (seq_drop C u1) A Z)"))
			#"w32_rowOk M L R W H (w32_jdg B C A Z)"
			(let ((b (w32ex-at 4 1)) (c (w32ex-at 4 2)) (a (w32ex-at 4 3)) (z (w32ex-at 4 4)))
				`(ax_mp tru ,(w32ex-puts '((b (ws_seqSet b)) (c (ws_seqSet c))
						(a (ax_mp a w32ex_stackSet)) (z (ax_mp z w32ex_stackSet)))
					(w32ex-ands
						`(opsSym ,(pair-eq b (pair-eq c (pair-eq a z))))
						`(mpbird (Lsyl w32ex_vecEq ,b) (La1i b)) `(mpbird (Lsyl w32ex_vecEq ,c) (La1i c))
						`(mpbird (Lsyl w32ex_stackEq ,a) (La1i a)) `(mpbird (Lsyl w32ex_stackEq ,z) (La1i z))
						`(mpbird (Lsyl (!! w32ex_branchEq i) ,(w32ex-ands b c a z)) (La1i h)))))))
		(theorem F pub w32ex_endRow ((M L R W H B A class) (b #"w32_vec B") (a #"w32_stack A"))
			#"w32_rowOk M L R W H (w32_jdg B mz A A)"
			'(!! w32ex_rowI i b (w32ex_vecOf (! seq_emptySeq seq_univ)) a a
				(orl (orl (iani (! mEqId mz) (w32ex_subRefl a))))))
		(theorem F w32ex_effectSuffix ((M L R W H B C A Z I N U K class)
				(n #"xSet N") (u #"xSet U") (k #"xSet K")
				(eff #"w32_effect M L B I N U") (pop #"w32_pop A N K")
				(p #"w32_prior W H B C (w32_cat U K) Z"))
			#"w32_suffixOk M L R W H B I C A Z"
			(let ((n (w32ex-at 3 1)) (u (w32ex-at 3 2)) (k (w32ex-at 3 3)))
				`(orl @ orl @ ax_mp tru ,(w32ex-puts '((n n) (u u) (k k))
					(w32ex-ands
						(eq-pred 'congr_w32_effect (append (map refl '(M L B I)) (list n u)) (lift 'eff))
						(eq-pred 'congr_w32_pop (list (refl 'A) n k) (lift 'pop))
						(eq-pred 'congr_w32_prior
							(append (map refl '(W H B C)) (list `(Lsyl congr_w32_cat (iand ,u ,k)) (refl 'Z))) (lift 'p)))))))
		(theorem F pub w32ex_effectRow ((M L R W H B C A Z I N U K class)
				(b #"w32_vec B") (c #"w32_vec C") (a #"w32_stack A") (z #"w32_stack Z")
				(ins #"xSet I") (hd #"w32_hasAt C mz I") (eff #"w32_effect M L B I N U")
				(n #"xSet N") (u #"xSet U") (k #"xSet K") (pop #"w32_pop A N K")
				(p #"w32_prior W H B (seq_drop C u1) (w32_cat U K) Z"))
			#"w32_rowOk M L R W H (w32_jdg B C A Z)"
			`(!! w32ex_rowI i b c a z @ orr @ ax_mp tru @ !! xPut i ins @ iand
				,(eq-pred 'congr_w32_hasAt (list (refl 'C) (refl 'mz) 'anr) (lift 'hd))
				,(eq-pred 'congr_w32_suffixOk
					(append (map refl '(M L R W H B)) (list 'anr (refl '(seq_drop C u1)) (refl 'A) (refl 'Z)))
					(lift '(w32ex_effectSuffix n u k eff pop p)))))

		(define (w32ex-rows seq lookups checks)
			(if (not (= (length lookups) (length checks))) (error "mismatched certificate rows: " (length lookups)))
			`(Lmpd (Lsyl anl (seq_bound ,seq))
				,(fold (lambda (rest item)
					(let ((i (car item)) (at (cadr item)) (ok (caddr item)))
						`(w32ex_caseStep ,(w32ex-nat i) (w32ex_rowAt ,seq ,at ,ok) ,rest)))
					'(La1i (absurd bytes_noZeroIndex))
					(zip (lambda (i row) (cons i row)) (iota 0 1 (length checks)) (zip (lambda (at ok) (list at ok)) lookups checks)))))
		(theorem F pub w32ex_rowAt ((M L R W N V K X class) (i j set))
			#"seq_of W N V -> w32_hasAt W K X -> w32_rowOk M L R W K X -> bytes_at W i j -> i = K -> w32_rowOk M L R W i j"
			(let ((xs (lambda (i) (w32ex-at 4 i))))
				`(exp @ exp @ exp @ exp
					,(eq-pred 'congr_w32_rowOk (append (map refl '(M L R W))
						(list 'anr `(Lmpd anr (Lmpd ,(xs 3) (sylc w32ex_atUnique ,(w32ex-up 4) ,(xs 1)))))) (xs 2)))))
	))
