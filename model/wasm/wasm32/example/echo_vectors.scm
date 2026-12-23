(define-library (model wasm wasm32 example echo_vectors)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add)
		(only (model wasm wasm32 example small) w32ex-all)
		(only (model wasm wasm32 example vec) w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (model wasm wasm32 example hi_program) hi-bits hi-unary)
		(prefix (only (model wasm wasm32 example echo_program) F) echo_program:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/echo_vectors"))
		(import-unit F echo_program:F)
		(def F echo_args () class
			#"seq_cons (w32_val u20 mz) (seq_cons (w32_val u20 mz) (seq_cons (w32_val u20 u1) (bytes_one (w32_val u20 u10))))")
		(def F echo_stack () class
			#"seq_cons (w32_val u20 u10) (seq_cons (w32_val u20 u1) (seq_cons (w32_val u20 mz) (seq_cons (w32_val u20 mz) mz)))")
		(define hi-width-set (w32ex-nset 32))
		(define hi-four (lia-nat 4))

		(define (hi-cases branch bound)
			(let ((no-zero '(exp @ Lmpd (Lsyl anr anr) @ Lsyl absurd @ Lsyl ordZeroLeast @ Lsyl indNatCv (Lsyl anl anr))))
				`(Lmpd (mpbird (aneq2d (Lsyl ordLtCongR (La1i ,(hi-unary 4)))) ,bound)
					,(fold (lambda (rest k)
						`(w32ex_caseStep ,(w32ex-nat k) ,(branch k) ,rest)) no-zero '(0 1 2 3)))))

		(define (hi-seq end sets)
			(foldr (lambda (x s) `(w32ex_consSeq ,x ,s)) end sets))
		(define (hi-at end hit sets k)
			(if (null? sets) hit
				(let ((tail (hi-seq end (cdr sets))))
					(if (= k 0) `(w32ex_consHead ,(car sets) ,tail)
						`(w32ex_consTail ,tail ,(hi-at end hit (cdr sets) (- k 1)))))))
		(define (hi-len4 seq) `(mpbir (seq_lenCong (Teqcom ,(hi-unary 4))) ,seq))
		(define (hi-rev-proof s t hit-s hit-t)
			(let ((row (lambda (k)
					(let ((j (- 3 k)))
						`(La1i (!! hi_revRow j ,s ,t ,(hit-s j) ,(hit-t k) ,(w32ex-nat k) ,(w32ex-nat j)
							(Teqtr (Taddeq1 ,(hi-unary (+ k 1))) (Teqtr (Taddeq2 ,(hi-unary j)) ,(lia-add (+ k 1) j)))))))))
				`(mEqTr (hi_revLen (w32ex_lenOf ,s)) @ seq_ext (seq_revSeq ,s) ,t @ !! ax_gen i @ !! ax_gen b @
					!! hi_fourRev j ,s ,t ,(hi-cases row 'Lid))))
		(define (hi-val-set n) `(xSetP ,hi-width-set ,(w32ex-nset n)))
		(define hi-stack-sets (map hi-val-set '(16 1 0 0)))
		(define hi-args-sets (map hi-val-set '(0 0 1)))
		(define hi-empty '(! seq_emptySeq seq_univ))
		(define hi-args-end `(mpbir (seq_lenCong (Teqcom Tb10)) (w32ex_oneSeq ,(hi-val-set 16))))
		(define (hi-args-at k) (hi-at hi-args-end `(w32ex_atZero ,(hi-val-set 16)) hi-args-sets k))
		(theorem F echo_stackSeq () #"seq_of echo_stack u4 seq_univ"
			(hi-len4 (hi-seq hi-empty hi-stack-sets)))
		(theorem F echo_argsSeq () #"seq_of echo_args u4 seq_univ"
			(hi-len4 (hi-seq hi-args-end hi-args-sets)))
		(theorem F echo_stackRev () #"w32_rev echo_stack = echo_args"
			(hi-rev-proof 'echo_stackSeq 'echo_argsSeq
				(lambda (k) (hi-at hi-empty #f hi-stack-sets k)) hi-args-at))
		(theorem F echo_typedRow ((K X class) (i v w set) (bound x set)
				(a #"w32_hasAt echo_args K (w32_val u20 X)") (n #"pNat X") (b #"yb_bits u20 X"))
			#"bytes_at echo_args i v /\ bytes_at (seq_rep u20 u4) i w -> i = K -> E. x w32_valRel v w x"
			`(exp @ !! xPut x (xSetN n) @ iand
				(iand (orld (Lsyl anr @ Lsyl (bi1i seq_repAt) @ Lsyl anr anll))
					(mpbird (Lsyl xBits @ iand (Lsyl anr @ Lsyl (bi1i seq_repAt) @ Lsyl anr anll) anr) (La1i b)))
				(mEqTrd (Lmpd anlr @ Lmpd (Lsyl anl anll) @ sylc w32ex_atUnique (La1i echo_argsSeq) (La1i a))
					(opsSym @ sylc xPairEq (Lsyl anr @ Lsyl (bi1i seq_repAt) @ Lsyl anr anll) anr))))
		(theorem F echo_typedRows ((i v w set) (bound x set))
			#"bytes_at echo_args i v /\ bytes_at (seq_rep u20 u4) i w -> E. x w32_valRel v w x"
			(hi-cases (lambda (k)
				(let ((n (list-ref '(0 0 1 16) k)))
					`(!! echo_typedRow x ,(hi-args-at k) ,(lia-nat n) ,(hi-bits n))))
				'(Lsyl anl @ Lsyl (bi1i seq_repAt) anr)))
		(theorem F pub echo_typedArgs () #"w32_typed echo_args (seq_rep u20 u4)"
			`(ax_mp tru @ !! xPut n ,(w32ex-nset 4) @ iand
				(iand (mpbird (Lsyl seq_lenCong anr) (La1i echo_argsSeq))
					(mpbird (Lsyl seq_lenCong anr) (La1i hi_paramSeq)))
				,(w32ex-all '(i v w) '(La1i (!! echo_typedRows x)))))

		(theorem F echo_stackFits () #"w32_fits echo_stack mz (w32_len (seq_rep u20 u4))"
			(let* ((p '(w32ex_lenOf hi_paramSeq)) (s '(w32ex_lenOf echo_stackSeq))
					(sum `(Teqtr (Taddeq2 ,p) (Tadd01 ,hi-four))))
				`(iani (mpbir (seq_lenCong ,s) echo_stackSeq)
					(iani (iani pZeroNat (mpbir (bNatCong ,p) ,hi-four))
						(mpbir (noteqi (ax_mp (ordLtCongR ,sum) (ax_mp (word_ltCongL ,s) bitr))) (ordIrrefl ,hi-four))))))
		(theorem F pub echo_takeTyped () #"w32_takeTyped echo_stack (seq_rep u20 u4) echo_args"
			'(iani (iani echo_stackFits (Teqcom (mEqTr (ws_revEq (mEqTr
				(hi_takeEq (w32ex_lenOf hi_paramSeq)) (ws_takeAll echo_stackSeq))) echo_stackRev))) echo_typedArgs))
		(theorem F pub echo_dropStack () #"seq_drop echo_stack (w32_len (seq_rep u20 u4)) = mz"
			'(mEqTr (hi_dropEq (w32ex_lenOf hi_paramSeq)) (ws_dropAll echo_stackSeq)))
))
