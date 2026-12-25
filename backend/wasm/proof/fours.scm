# The operands of a call of fd_read or fd_write
(define-library (backend wasm proof fours)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (model wasm wasm32 example hi_program) hi-bits)
		(only (model wasm wasm32 example hi_vectors) hi-cases hi-seq hi-at hi-len4 hi-rev-proof hi-width-set hi-val-set)
		(prefix (only (backend wasm proof hosted) F) backend/wasm/proof/hosted:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/fours"))
		(import-unit F backend/wasm/proof/hosted:F)

		(def F bwd_four ((Z class)) class #"seq_cons (w32_val u20 u8) (seq_cons (w32_val u20 u1) (seq_cons (w32_val u20 mz) (seq_cons (w32_val u20 Z) mz)))")
		(def F bwd_fourArgs ((Z class)) class #"seq_cons (w32_val u20 Z) (seq_cons (w32_val u20 mz) (seq_cons (w32_val u20 u1) (bytes_one (w32_val u20 u8))))")

		(define first `(xSetP ,hi-width-set xSetS))
		(define stack-sets (list (hi-val-set 8) (hi-val-set 1) (hi-val-set 0) first))
		(define args-sets (list first (hi-val-set 0) (hi-val-set 1)))
		(define empty '(! seq_emptySeq seq_univ))
		(define last-seq `(mpbir (seq_lenCong (Teqcom Tb10)) (w32ex_oneSeq ,(hi-val-set 8))))
		(define (args-at k) (hi-at last-seq `(w32ex_atZero ,(hi-val-set 8)) args-sets k))
		(theorem F bwd_fourSeq ((z set)) "seq_of (bwd_four z) u4 seq_univ" (hi-len4 (hi-seq empty stack-sets)))
		(theorem F bwd_argsSeq ((z set)) "seq_of (bwd_fourArgs z) u4 seq_univ" (hi-len4 (hi-seq last-seq args-sets)))
		(theorem F bwd_fourRev ((z set)) "w32_rev (bwd_four z) = bwd_fourArgs z"
			(hi-rev-proof 'bwd_fourSeq 'bwd_argsSeq (λ (k) (hi-at empty #f stack-sets k)) args-at))
		(theorem F bwd_rowTyped ((S K X class) (Q wff) (i v w set) (bound x set)
				(s "seq_of S u4 seq_univ") (a "w32_hasAt S K (w32_val u20 X)") (n "xSet X") (b "Q -> yb_bits u20 X"))
			#"Q /\ (bytes_at S i v /\ bytes_at (seq_rep u20 u4) i w) -> i = K -> E. x w32_valRel v w x"
			(let ((width '(Lsyl anr (Lsyl (bi1i seq_repAt) (Lsyl anr (Lsyl anr anll))))))
				`(exp (!! xPut x n (iand
					(iand (orld ,width) (mpbird (Lsyl xBits (iand ,width anr)) (Lsyl b (Lsyl anl anll))))
					(mEqTrd (Lmpd anlr (Lmpd (Lsyl anl (Lsyl anr anll)) (sylc w32ex_atUnique (La1i s) (La1i a)))) (opsSym (sylc xPairEq ,width anr))))))))
		(theorem F bwd_argsRows ((z i v w set) (bound x set)) #"yb_bits u20 z /\ (bytes_at (bwd_fourArgs z) i v /\ bytes_at (seq_rep u20 u4) i w) -> E. x w32_valRel v w x"
			(hi-cases
				(λ (k) `(!! bwd_rowTyped x bwd_argsSeq ,(args-at k) ,@(if (= k 0) '(xSetS Lid)
					(let ((n (list-ref '(#f 0 1 8) k))) (list (w32ex-nset n) `(La1i ,(hi-bits n)))))))
				'(Lsyl anl (Lsyl (bi1i seq_repAt) (Lsyl anr anr)))))
		(define four-len '(w32ex_lenOf hi_paramSeq))
		(theorem F bwd_fourFits ((S class) (s "seq_of S u4 seq_univ")) "w32_fits S mz (w32_len (seq_rep u20 u4))"
			(let ((four (lia-nat 4)))
				`(iani (mpbir (seq_lenCong (w32ex_lenOf s)) s) (iani (iani pZeroNat (mpbir (bNatCong ,four-len) ,four))
					(mpbir (noteqi (ax_mp (ordLtCongR (Teqtr (Taddeq2 ,four-len) (Tadd01 ,four))) (ax_mp (word_ltCongL (w32ex_lenOf s)) bitr))) (ordIrrefl ,four))))))
		(theorem F pub bwd_takeFour ((z set) (bound n i v w x set)) "yb_bits u20 z -> w32_takeTyped (bwd_four z) (seq_rep u20 u4) (bwd_fourArgs z)"
			`(iand
				(La1i (iani (bwd_fourFits bwd_fourSeq) (Teqcom (mEqTr (ws_revEq (mEqTr (hi_takeEq ,four-len) (ws_takeAll bwd_fourSeq))) bwd_fourRev))))
				(!! xPut n ,(w32ex-nset 4) (iand
					(iand (mpbird (Lsyl seq_lenCong anr) (La1i bwd_argsSeq)) (mpbird (Lsyl seq_lenCong anr) (La1i hi_paramSeq)))
					(!! iald i (!! iald v (!! iald w (exp (Lsyl (!! bwd_argsRows x) (iand (Lsyl anl anl) anr))))))))))
		(theorem F pub bwd_dropFour ((z set)) "seq_drop (bwd_four z) (w32_len (seq_rep u20 u4)) = mz" `(mEqTr (hi_dropEq ,four-len) (ws_dropAll bwd_fourSeq)))
		(theorem F pub bwd_fourVec ((z set)) "w32_vec (bwd_four z)" '(w32ex_vecOf bwd_fourSeq))
	))
