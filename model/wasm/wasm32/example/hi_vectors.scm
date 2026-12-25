(define-library (model wasm wasm32 example hi_vectors)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add)
		(only (model wasm wasm32 example small) w32ex-puts w32ex-all)
		(only (model wasm wasm32 example vec) w32ex-nat w32ex-lt)
		(only (model wasm wasm32 example body) w32ex-nset)
		(prefix (only (model wasm wasm32 example program) F) program:)
		(prefix (only (model wasm wasm32 example i32) F) i32:))
	(export F hi-cases hi-seq hi-at hi-len4 hi-rev-proof hi-width-set hi-val-set)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi_vectors"))
		(import-unit F program:F)
		(import-unit F i32:F)
		(def F hi_args () class
			#"seq_cons (w32_val u20 u1) (seq_cons (w32_val u20 mz) (seq_cons (w32_val u20 u1) (bytes_one (w32_val u20 u10))))")
		(def F hi_stack () class
			#"seq_cons (w32_val u20 u10) (seq_cons (w32_val u20 u1) (seq_cons (w32_val u20 mz) (seq_cons (w32_val u20 u1) mz)))")
		(define hi-width-set (w32ex-nset 32))
		(define hi-four (lia-nat 4))

		(theorem F hi_repEq ((X Y N class)) #"X = Y -> seq_rep X N = seq_rep Y N"
			'(!! mAbsCond a @ !! exeqd i @ !! exeqd b @ aneq2d @ aneq2d @ Teqeq2))
		(theorem F hi_repWidth ((x set) (bound t set)) #"x = u20 -> x ec. {t | w32_width t}"
			'(mpbird (La1i (!! mBeta t @ oreqd (Lsyl Teqeq1 @ Lsyl (bi2i mSetEq) Lid) (Lsyl Teqeq1 @ Lsyl (bi2i mSetEq) Lid))) (orld Lid)))
		(theorem F pub hi_paramSeq () #"seq_of (seq_rep u20 u4) u4 seq_univ"
			`(ax_mp ,hi-width-set @ !! opsUse x Lid @ mpbid (Lsyl seq_ofCong (Lsyl hi_repEq anr)) @
				Lmpd (La1i seq_univAt) (La1i (ax_mp ,hi-four seq_repSeq))))
		(theorem F pub hi_paramWidths () #"w32_widths (seq_rep u20 u4)"
			(let ((len '(w32ex_lenOf hi_paramSeq)))
				`(iani (mpbir (seq_lenCong ,len) @ ax_mp ,hi-width-set @ !! opsUse x Lid @
					mpbid (Lsyl seq_ofCong (Lsyl hi_repEq anr)) @
					Lmpd (Lsyl (!! hi_repWidth t) anr) (La1i (ax_mp ,hi-four seq_repSeq)))
					(mpbir (xBits (iani (! mEqId u20) ,len))
						(w32ex_bits32 ,hi-four (gLt ,(lia-nat (- (expt 2 32) 5))
							(Teqtr (Taddeq1 (Tsucb0 ,(lia-nat 2))) ,(lia-add 5 (- (expt 2 32) 5)))))))))

		# Four explicit index cases; lengths and row lookups use unary numerals.
		(define (hi-succ n)
			(case n
				((0) '(Teqcom Tb10))
				((1 3) `(Teqtr (Tsucb1 ,(lia-nat (quotient n 2))) (Tb0eq ,(hi-succ (quotient n 2)))))
				(else `(Tsucb0 ,(lia-nat (quotient n 2))))))
		(define (hi-binary n)
			(if (= n 0) '(! mEqId mz) `(Teqtr (Tsuceq ,(hi-binary (- n 1))) ,(hi-succ (- n 1)))))
		(define (hi-cases branch bound)
			(let ((no-zero '(exp @ Lmpd (Lsyl anr anr) @ Lsyl absurd @ Lsyl ordZeroLeast @ Lsyl indNatCv (Lsyl anl anr))))
				`(Lmpd (mpbird (aneq2d (Lsyl ordLtCongR (La1i ,(hi-binary 4)))) ,bound)
					,(fold (lambda (rest k)
						`(w32ex_caseStep ,(w32ex-nat k) ,(branch k) ,rest)) no-zero '(0 1 2 3)))))

		(theorem F hi_atHit ((S X class) (i b set) (bound j v set))
			#"w32_hasAt S i X -> b = X -> bytes_at S i b"
			'(!! eex j @ !! eex v @ exp @ mpbird
				(Lsyl edgeR @ Lsyl (bi1i mSetEq) @ mEqTrd anr (opsSym (Lsyl anlr anl))) @
				mpbid (Lsyl edgeL @ Lsyl (bi1i mSetEq) (Lsyl anll anl)) (Lsyl anr anl)))
		(theorem F hi_atIff ((S N X class) (i b set))
			#"seq_of S N seq_univ -> w32_hasAt S i X -> (bytes_at S i b <-> b = X)"
			'(exp @ ibid
				(exp @ Lmpd (La1i mEqId) @ Lmpd anr @ sylc w32ex_atUnique (Lsyl anl anl) (Lsyl anr anl))
				(exp @ sylc (!! hi_atHit j v) (Lsyl anr anl) anr)))
		(theorem F hi_hasIdx ((S X I J class)) #"I = J -> (w32_hasAt S I X <-> w32_hasAt S J X)"
			'(!! exeqd a @ !! exeqd b @ aneq1d @ aneq1d @ Teqeq2))
		(define (hi-has-cong fact eq) `(mpbird (Lsyl hi_hasIdx ,eq) (La1i ,fact)))

		# At index k of the result, compare the source row at 3-k with the destination row at k.
		(theorem F hi_revRow ((S T X K J class) (i b set) (bound j set)
				(s #"seq_of S u4 seq_univ") (t #"seq_of T u4 seq_univ")
				(a #"w32_hasAt S J X") (c #"w32_hasAt T K X")
				(k #"pNat K") (l #"pNat J") (n #"pAdd (ms K) J = u4"))
			#"i = K -> (bytes_at (seq_rev S u4) i b <-> bytes_at T i b)"
			`(!! opsUse j (La1i (xSetN l)) @ bitrd
				(Lmpd (mEqTrd (Lsyl Taddeq1 (Tsuceqd anl)) (mEqTrd (Lsyl Taddeq2 anr) (La1i n))) @ sylc seq_revIndex
					(Lsyl powFin (mpbird (Lsyl bNatCong anl) (La1i k))) (Lsyl powFin (mpbird (Lsyl bNatCong anr) (La1i l)))) @ bitrd
				(Lmpd ,(hi-has-cong 'a 'anr) (Lsyl hi_atIff (La1i s)))
				(Lsyl bicom (Lmpd ,(hi-has-cong 'c 'anl) (Lsyl hi_atIff (La1i t))))))

		(theorem F hi_repHit ((K class) (k #"pNat K") (lt #"paLT K u4"))
			#"w32_hasAt (seq_rep u20 u4) K u20"
			`(ax_mp tru ,(w32ex-puts `((i (xSetN k)) (b ,hi-width-set))
				'(iand (iand anlr anr) (Lsyl (bi2i seq_repAt) @ iand
					(iand (Lsyl powFin (mpbird (Lsyl bNatCong anlr) (La1i k)))
						(mpbird (Lsyl word_ltCongL anlr) (La1i lt))) anr)))))
		(theorem F hi_fourRev ((S T class) (i b set) (bound j set)
				(s #"seq_of S u4 seq_univ") (t #"seq_of T u4 seq_univ")
				(h #"word_below u4 i -> (bytes_at (seq_rev S u4) i b <-> bytes_at T i b)"))
			#"bytes_at (seq_rev S u4) i b <-> bytes_at T i b"
			'(ax_mp tru @ seq_guardIff
				(exp @ Lsyl anl @ Lsyl (bi1i (!! seq_revAt j)) anr)
				(exp @ Lsyl anl @ sylc seq_bound (La1i t) anr) (La1i h)))
		(theorem F hi_revLen ((S N M class)) #"N = M -> seq_rev S N = seq_rev S M"
			'(!! mAbsCond a @ !! exeqd p @ !! exeqd q @ aneq2d @ aneqd (aneq2d ordLtCongR)
				(!! exeqd j @ aneqd (aneq2d Teqeq2) (La1i Lbiid))))
		(define (hi-seq end sets)
			(foldr (lambda (x s) `(w32ex_consSeq ,x ,s)) end sets))
		(define (hi-at end hit sets k)
			(if (null? sets) hit
				(let ((tail (hi-seq end (cdr sets))))
					(if (= k 0) `(w32ex_consHead ,(car sets) ,tail)
						`(w32ex_consTail ,tail ,(hi-at end hit (cdr sets) (- k 1)))))))
		(define (hi-len4 seq) `(mpbir (seq_lenCong (Teqcom ,(hi-binary 4))) ,seq))
		(define (hi-rev-proof s t hit-s hit-t)
			(let ((row (lambda (k)
					(let ((j (- 3 k)))
						`(La1i (!! hi_revRow j ,s ,t ,(hit-s j) ,(hit-t k) ,(w32ex-nat k) ,(w32ex-nat j)
							(Teqtr (Taddeq1 ,(hi-binary (+ k 1))) (Teqtr (Taddeq2 ,(hi-binary j)) ,(lia-add (+ k 1) j)))))))))
				`(mEqTr (hi_revLen (w32ex_lenOf ,s)) @ seq_ext (seq_revSeq ,s) ,t @ !! ax_gen i @ !! ax_gen b @
					!! hi_fourRev j ,s ,t ,(hi-cases row 'Lid))))
		(theorem F pub hi_paramRev ()
			#"w32_rev (seq_rep u20 u4) = seq_cons u20 (seq_cons u20 (seq_cons u20 (bytes_one u20)))"
			(let* ((sets (list hi-width-set hi-width-set hi-width-set)) (end `(w32ex_oneSeq ,hi-width-set)))
				(hi-rev-proof 'hi_paramSeq
					(hi-len4 (hi-seq `(mpbir (seq_lenCong (Teqcom Tb10)) ,end) sets))
					(lambda (k) `(hi_repHit ,(w32ex-nat k) (mpbir (ordLtCongR (Teqcom ,(hi-binary 4))) ,(w32ex-lt k 4))))
					(lambda (k) (hi-at `(mpbir (seq_lenCong (Teqcom Tb10)) ,end) `(w32ex_atZero ,hi-width-set) sets k)))))

		(define (hi-val-set n) `(xSetP ,hi-width-set ,(w32ex-nset n)))
		(define hi-stack-sets (map hi-val-set '(16 1 0 1)))
		(define hi-args-sets (map hi-val-set '(1 0 1)))
		(define hi-empty '(! seq_emptySeq seq_univ))
		(define hi-args-end `(mpbir (seq_lenCong (Teqcom Tb10)) (w32ex_oneSeq ,(hi-val-set 16))))
		(define (hi-args-at k) (hi-at hi-args-end `(w32ex_atZero ,(hi-val-set 16)) hi-args-sets k))
		(theorem F hi_stackSeq () #"seq_of hi_stack u4 seq_univ"
			(hi-len4 (hi-seq hi-empty hi-stack-sets)))
		(theorem F hi_argsSeq () #"seq_of hi_args u4 seq_univ"
			(hi-len4 (hi-seq hi-args-end hi-args-sets)))
		(theorem F hi_stackRev () #"w32_rev hi_stack = hi_args"
			(hi-rev-proof 'hi_stackSeq 'hi_argsSeq
				(lambda (k) (hi-at hi-empty #f hi-stack-sets k)) hi-args-at))
		(define (hi-bits n)
			`(w32ex_bits32 ,(lia-nat n) (gLt ,(lia-nat (- (expt 2 32) n 1))
				(Teqtr (Taddeq1 ,(hi-succ n)) ,(lia-add (+ n 1) (- (expt 2 32) n 1))))))
		(theorem F hi_typedRow ((K X class) (i v w set) (bound x set)
				(a #"w32_hasAt hi_args K (w32_val u20 X)") (n #"pNat X") (b #"yb_bits u20 X"))
			#"bytes_at hi_args i v /\ bytes_at (seq_rep u20 u4) i w -> i = K -> E. x w32_valRel v w x"
			`(exp @ !! xPut x (xSetN n) @ iand
				(iand (orld (Lsyl anr @ Lsyl (bi1i seq_repAt) @ Lsyl anr anll))
					(mpbird (Lsyl xBits @ iand (Lsyl anr @ Lsyl (bi1i seq_repAt) @ Lsyl anr anll) anr) (La1i b)))
				(mEqTrd (Lmpd anlr @ Lmpd (Lsyl anl anll) @ sylc w32ex_atUnique (La1i hi_argsSeq) (La1i a))
					(opsSym @ sylc xPairEq (Lsyl anr @ Lsyl (bi1i seq_repAt) @ Lsyl anr anll) anr))))
		(theorem F hi_typedRows ((i v w set) (bound x set))
			#"bytes_at hi_args i v /\ bytes_at (seq_rep u20 u4) i w -> E. x w32_valRel v w x"
			(hi-cases (lambda (k)
				(let ((n (list-ref '(1 0 1 16) k)))
					`(!! hi_typedRow x ,(hi-args-at k) ,(lia-nat n) ,(hi-bits n))))
				'(Lsyl anl @ Lsyl (bi1i seq_repAt) anr)))
		(theorem F pub hi_typedArgs () #"w32_typed hi_args (seq_rep u20 u4)"
			`(ax_mp tru @ !! xPut n ,(w32ex-nset 4) @ iand
				(iand (mpbird (Lsyl seq_lenCong anr) (La1i hi_argsSeq))
					(mpbird (Lsyl seq_lenCong anr) (La1i hi_paramSeq)))
				,(w32ex-all '(i v w) '(La1i (!! hi_typedRows x)))))

		(theorem F hi_takeEq ((S N M class)) #"N = M -> seq_take S N = seq_take S M"
			'(!! mAbsCond a @ !! exeqd i @ !! exeqd b @ aneq2d @ aneqd (aneq2d ordLtCongR)
				(!! exeqd j @ aneq2d (La1i Lbiid))))
		(theorem F hi_dropEq ((S N M class)) #"N = M -> seq_drop S N = seq_drop S M"
			'(!! mAbsCond a @ !! exeqd i @ !! exeqd b @ aneq2d @ aneq2d @ !! exeqd j @ aneqd (Lsyl Teqeq1 Taddeq1) (La1i Lbiid)))
		(theorem F hi_stackFits () #"w32_fits hi_stack mz (w32_len (seq_rep u20 u4))"
			(let* ((p '(w32ex_lenOf hi_paramSeq)) (s '(w32ex_lenOf hi_stackSeq))
					(sum `(Teqtr (Taddeq2 ,p) (Tadd01 ,hi-four))))
				`(iani (mpbir (seq_lenCong ,s) hi_stackSeq)
					(iani (iani pZeroNat (mpbir (bNatCong ,p) ,hi-four))
						(mpbir (noteqi (ax_mp (ordLtCongR ,sum) (ax_mp (word_ltCongL ,s) bitr))) (ordIrrefl ,hi-four))))))
		(theorem F pub hi_takeTyped () #"w32_takeTyped hi_stack (seq_rep u20 u4) hi_args"
			'(iani (iani hi_stackFits (Teqcom (mEqTr (ws_revEq (mEqTr
				(hi_takeEq (w32ex_lenOf hi_paramSeq)) (ws_takeAll hi_stackSeq))) hi_stackRev))) hi_typedArgs))
		(theorem F pub hi_dropStack () #"seq_drop hi_stack (w32_len (seq_rep u20 u4)) = mz"
			'(mEqTr (hi_dropEq (w32ex_lenOf hi_paramSeq)) (ws_dropAll hi_stackSeq)))
))
