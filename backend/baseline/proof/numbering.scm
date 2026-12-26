# The numbers of the blocks that the records of a program of the Lisp's dialect split off, and what is known at the start of each block of rank 1
(define-library (backend baseline proof numbering)
	(import (owl toplevel)
		(core file)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs open)
		(backend object proof tac)
		(only (backend baseline proof lisps) related)
		(prefix (only (backend baseline proof course) F) backend/baseline/proof/course:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/numbering"))
		(import-unit F backend/baseline/proof/course:F)
		(define (str . parts) (flat (apply string-append parts)))

		# --The items that split a block off
		(define splits #"(blp_splits i \/ i = blc_op_program)")
		(define (splits-of f y) (str "(" f " = pr (pr i n) x /\\ (" splits #" /\ " y #" = u1 \/ ~ " splits #" /\ " y " = mz))"))
		(def F pub blp_splitsAt ((F Y class) (dummy i n x set)) wff (str "E. i E. n E. x " (splits-of "F" "Y")))
		(def F pub blp_splitsOff ((dummy f y set)) class "relationClass f y (blp_splitsAt f y)")
		(theorem F blp_splitsC ((F G Y Z class)) #"F = G /\ Y = Z -> (blp_splitsAt F Y <-> blp_splitsAt G Z)" (proof (by congr)))
		(theorem F blp_splitsIs ((f y set)) "pr f y e. blp_splitsOff <-> blp_splitsAt f y"
			(named `(bitr3 xEdge (!! relationAt f1 y1 @ exp @ Lsyl blp_splitsC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(def F pub blp_left ((K R A class) (dummy n set)) wff #"E. n (blt_sum blp_splitsOff R n /\ pAdd A n = K)")

		# --What the entries say
		(def F pub blp_anyWordAt ((E J W class)) wff #"(pNat J /\ paLT J E) /\ W = blc_any_type")
		(define F (related F 'blp_anyWords '(E) 'blp_anyWordAt))
		(def F pub blp_entry ((E B N X class) (dummy s set)) wff "E. s pr B (pr s (pr N X)) e. E")
		(define last-names "(Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))")
		(def F pub blp_entries ((E K class) (dummy b s n x set)) wff
			(str #"blr_single E /\ A. b A. s A. n A. x (pr b (pr s (pr n x)) e. E ->
			(pNat b /\ paLT b K) /\ ((pNat n /\ paLT n " last-names #") /\ (pr mz blc_any_type e. x /\ pr u1 blc_any_type e. x)))"))

		# --The records of a body
		(define (more w) (str "(blr_lispTyped X (ms (ms N)) " w ")"))
		(def F pub blp_opSplits ((E N X F A W B class) (dummy c g i j q b a r m k x set)) wff
			(str #"((E. c F = ll_const c \/ E. g E. i E. j F = ll_var g i j) /\ (W = blc_any_type /\ B = A)) \/ (
			(E. x F = ll_isFalse x /\ (W = u1 /\ B = A)) \/ (
			((E. q E. b E. g F = ll_closure q b g \/ (E. g E. x F = ll_bind g x \/ E. b E. a F = ll_frame b a)) /\
				(W = blc_any_type /\ (B = ms A /\ blp_entry E A (ms N) " (more "blc_any_type") #"))) \/
			E. r E. g E. m ((F = ll_rec r g /\ (pNat m /\ blv_row r mz m)) /\ (W = blc_any_type /\ (B = pAdd A (ms m) /\
				A. k (paLT k (ms m) -> blp_entry E (pAdd A k) (ms N) " (more "blc_any_type") "))))))"))
		(def F pub blp_isSplit ((U N K V X A B class)) class "pr (blv_isCode U N K V) (pr X (pr A B))")
		(define rule-text
			#"E. u E. n E. f E. k E. v E. w E. x E. t E. a E. b E. c (((blv_lispOp O C L n u f w /\ blp_opSplits E n x f a t c) /\
				blp_isSplit w (ms n) k v (blr_lispTyped x (ms (ms n)) t) c b e. i) /\ y = blp_isSplit u n (yb_let n f k) v x a b) \/ (
			E. u E. n E. y1 E. k E. j E. v E. w E. e E. x E. a E. b E. c ((blv_record O u (blv_put (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz y1 mz mz mz) mz w /\
				(blp_isSplit w n k e x a c e. i /\ blp_isSplit e n j v x c b e. i)) /\ y = blp_isSplit u n (yb_branch y1 k j) v x a b) \/ (
			E. u E. n E. k E. y1 E. v E. x E. a ((blv_record O u (blv_put (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz k y1 mz mz) mz v /\ pNat a) /\
				y = blp_isSplit u n (ll_return k y1) v x a a) \/
			E. u E. n E. y1 E. l E. k E. e E. v E. x E. a (((blv_record O u (blv_put (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) mz mz y1 k mz e) (pAdd e n) v /\
				(blv_args O u e l /\ blv_zeros O u e n)) /\ (pNat a /\ blp_entry E a n x)) /\ y = blp_isSplit u n (ll_apply y1 l k) v x a (ms a))))")
		(def F pub blp_splitRule ((O C L E class) (dummy i y u v w n k j y1 f l e x t a b c set)) class (str "relationClass i y (" rule-text ")"))
		(def F pub blp_bodySplits ((O C L E U N K V X A B class)) wff "sx_ind (blp_splitRule O C L E) (blp_isSplit U N K V X A B)")

		# --The blocks of the Lisp's program, and all of it
		(def F pub blp_blockSplits ((O W C L E U B V A Z class) (dummy a k e w set)) wff
			(str #"E. a E. k E. w (pr B a e. C /\ (
			((pr B (pr blv_lambdaTypes k) e. W /\ blv_record O U (blv_put (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u2))))) mz mz a mz mz mz) mz w) /\
				(blp_entry E a u2 (blp_anyWords (ms (ms u2))) /\ blp_bodySplits O C L E w u2 k V (blp_anyWords (ms (ms u2))) A Z)) \/
			E. e ((pr B (pr (blv_frameTypes (pAdd e (Tb1 u1))) k) e. W /\
				(blv_record O U (blv_put (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 u2))))) mz mz a mz mz mz) e w /\ blv_zeros O U mz e)) /\
				(blp_entry E a (pAdd e (Tb1 u1)) (blp_anyWords (ms (ms (pAdd e (Tb1 u1))))) /\
					blp_bodySplits O C L E w (pAdd e (Tb1 u1)) k V (blp_anyWords (ms (ms (pAdd e (Tb1 u1))))) A Z))))"))
		(define blocks-text #"E. u E. a (pNat a /\ y = pr (pr (pr u mz) u) (pr a a)) \/
			E. u E. b E. d E. v E. w E. a E. c E. z (((~ pr b mz e. d /\ blp_blockSplits O W C L E u b w a c) /\ pr (pr (pr w d) v) (pr c z) e. i) /\
				y = pr (pr (pr u (yb_set d b mz)) v) (pr a z))")
		(def F pub blp_blocksRule ((O W C L E class) (dummy i y u v w b d a c z set)) class (str "relationClass i y (" blocks-text ")"))
		(define names "mz (blp_anyWords u2)")
		(def F pub blp_noNames ((E N S class) (dummy b i set)) wff (str
			#"A. b ((pNat b /\ ~ paLT lz_runtimeBlocks b) -> blp_entry E b " names #") /\ A. i ((pNat i /\ ~ paLT S i) -> blp_entry E (pAdd N i) " names ")"))
		(def F pub blz_books ((O W C L E N S D U V K class)) wff
			#"(pNat K /\ blp_entries E K) /\ (blp_noNames E N S /\ sx_ind (blp_blocksRule O W C L E) (pr (pr (pr U D) V) (pr (pAdd (ms N) S) K)))")
	))
