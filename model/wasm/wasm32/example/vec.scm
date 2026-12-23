(define-library (model wasm wasm32 example vec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-zero-set)
		(prefix (only (model wasm wasm32 example small) F) small:))
	(export F w32ex-nat w32ex-lt w32ex-vecSeq w32ex-vecAt)
	(begin
		(define F (unit "model/wasm/wasm32/example/vec"))
		(import-unit F small:F)

		(theorem F pub w32ex_vecOf ((S N class)) #"seq_of S N seq_univ -> w32_vec S"
			'(mpbird (Lsyl seq_lenCong (Lsyl (! w32ex_lenOf S N seq_univ) Lid)) Lid))
		(theorem F pub w32ex_consSeq ((X S N class) (x #"xSet X") (s #"seq_of S N seq_univ"))
			#"seq_of (seq_cons X S) (ms N) seq_univ"
			'(ws_consSeq (ws_univ x) s))
		(theorem F pub w32ex_consHead ((X S N V class) (x #"xSet X") (s #"seq_of S N V"))
			#"w32_hasAt (seq_cons X S) mz X"
			`(ax_mp tru ,(w32ex-puts `((i ,w32ex-zero-set) (b x))
				'(iand (iand anlr anr) (mpbird (Lsyl (seq_consHead s) anlr) anr)))))
		(theorem F pub w32ex_consTail ((Y S N V I X class))
			#"seq_of S N V -> w32_hasAt S I X -> w32_hasAt (seq_cons Y S) (ms I) X"
			'(Lcom12 @ !! eex j @ !! eex b @ Lcom12 @ exp @ !! opsUse i (La1i successorExists) @
				Lsyl (!! iex i) @ Lsyl (!! iex b) @ iand
				(iand (mEqTrd (Lsyl mSuccBridge anr) (Tsuceqd (Lsyl anll (Lsyl anr anl))))
					(Lsyl anlr (Lsyl anr anl)))
				(sylc bytes_catAtR (Lsyl anr (Lsyl anr anl))
					(mEqTrd
						(Dadd11 (word_belowNat (Lsyl anl (sylc seq_bound (Lsyl anl anl) (Lsyl anr (Lsyl anr anl))))))
						(opsSym (Lsyl mSuccBridge anr))))))
		(theorem F pub w32ex_atUnique ((S N V K X class) (i b set))
			#"seq_of S N V -> w32_hasAt S K X -> bytes_at S i b -> i = K -> b = X"
			(let* ((hit (w32ex-up 3)) (known `(Lsyl anr ,hit))
					(idx `(mEqTrd anr (opsSym (Lsyl anll ,hit))))
					(at `(mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) ,idx)) ,known)))
				`(Lcom12 @ !! eex j @ !! eex v @ exp @ exp @ exp @ mEqTrd
					(Lsyl (bi2i mSetEq) (Lmpd ,at (sylc seq_unique ,(w32ex-at 3 1) anlr)))
					(Lsyl anlr ,hit))))

		# Finite index cases, with the bound decreasing by one on each recursive use.
		(theorem F w32ex_belowSucc ((N class) (i set))
			#"pNat N -> word_below (ms N) i -> i = N \/ word_below N i"
			'(exp @ Lmpd (sylc ordSuccBound (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anr anr)) @ eord
				(exp @ orld @ mpbid (sylc pPeano2 (Lsyl indNatCv (Lsyl anl (Lsyl anr anl))) anll) anr)
				(exp @ orrd @ iand (Lsyl anl (Lsyl anr anl))
					(mpbid (sylc ordSucc (Lsyl indNatCv (Lsyl anl (Lsyl anr anl))) anll) anr))))
		(theorem F pub w32ex_caseStep ((G P wff) (N class) (i set) (n #"pNat N")
				(last #"G -> i = N -> P") (rest #"G -> word_below N i -> P"))
			#"G -> word_below (ms N) i -> P"
			'(exp @ Lmpd (Lsyl (w32ex_belowSucc n) anr) @ eord (Lsyl last anl) (Lsyl rest anl)))

		(theorem F w32ex_dropEq ((S T K J class)) #"S = T -> K = J -> seq_drop S K = seq_drop T J"
			'(exp @ !! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux4 @ aneq2d @ aneq2d @ !! exeqd aux3 @ aneqd
				(Teqeq1d (Lsyl Taddeq1 anr)) (Lsyl seq_edgeCong anl)))
		(theorem F pub w32ex_dropCons ((X S N V class)) #"seq_of S N V -> seq_drop (seq_cons X S) u1 = S"
			'(mEqTrd (La1i (w32ex_dropEq mEqId Tb10)) ws_popCons))
		(theorem F pub w32ex_consOne ((X class) (x #"xSet X")) #"seq_cons X mz = bytes_one X"
			'(mEqTr (ws_catEq mEqId (mEqTr (Teqcom Tb10) (Teqcom (w32ex_lenOf (w32ex_oneSeq x)))) mEqId)
				(ws_appEmptyR (w32ex_oneSeq x))))
		(theorem F pub w32ex_dropOne ((X class) (x #"xSet X")) #"seq_drop (bytes_one X) u1 = mz"
			'(mEqTr (w32ex_dropEq (Teqcom (w32ex_consOne x)) mEqId) (w32ex_dropCons (! seq_emptySeq seq_univ))))
		(theorem F pub w32ex_revOne ((X class) (x #"xSet X")) #"w32_rev (bytes_one X) = bytes_one X"
			'(mEqTr (ws_revEq (Teqcom (w32ex_consOne x))) (mEqTr (ws_revOne x) (w32ex_consOne x))))

		# Unary lengths and indices match the output of seq_cons without arithmetic normalization.
		(define (w32ex-nat n) (if (= n 0) 'pZeroNat `(pSuccNat ,(w32ex-nat (- n 1)))))
		(define (w32ex-lt i j)
			(if (= (+ i 1) j) `(ordLtSuccSelf ,(w32ex-nat i))
				`(ordTrans ,(w32ex-nat i) ,(w32ex-lt i (- j 1)) (ordLtSuccSelf ,(w32ex-nat (- j 1))))))
		# Supply sethood proofs in the same order as the entries of a cons chain ending in mz.
		(define (w32ex-vecSeq sets)
			(foldr (lambda (x s) `(w32ex_consSeq ,x ,s)) '(! seq_emptySeq seq_univ) sets))
		(define (w32ex-vecAt sets i)
			(let ((tail (w32ex-vecSeq (cdr sets))))
				(if (= i 0) `(w32ex_consHead ,(car sets) ,tail)
					`(w32ex_consTail ,tail ,(w32ex-vecAt (cdr sets) (- i 1))))))))
