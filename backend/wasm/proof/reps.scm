# Vectors of 1 value repeated
(define-library (backend wasm proof reps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth num)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof stack) F) backend/wasm/proof/stack:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/reps"))
		(import-unit F backend/wasm/proof/stack:F)
		(define F (congr-lemmas F '((seq_rev 2 #f))))
		(define s64 (num 64))

		(theorem F bwv_elEq ((V A class) (w set)) "w = A -> (w ec. V <-> A e. V)" '(bitrd (ibid (a1i sx_elOf) (a1i sx_elAt)) (ibid xElL (Lsyl xElL (opsSym Lid)))))
		(theorem F bwv_repOf ((V N class)) "u40 e. V -> pNat N -> seq_of (seq_rep u40 N) N V"
			`(exp (!! opsUse w (La1i ,s64) (mpbid (Lsyl seq_ofCong (Lsyl sxb_repX anr)) (sylc seq_repSeq ,(pth 'anl 'anr) (mpbird (Lsyl bwv_elEq anr) ,(pth 'anl 'anl)))))))
		(theorem F bwv_constIs ((X class) (b set) (bound y set)) "b ec. {y | y = X} <-> b = X" '(!! mBeta y bEqSet1))
		(theorem F bwv_constAt ((A N X class) (i b set) (bound y set)) #"seq_of A N {y | y = X} /\ bytes_at A i b -> word_below N i /\ b = X"
			'(Lsyl (bi1i (aneq2i (!! bwv_constIs y))) (sylc seq_bound anl anr)))
		(theorem F bwv_constBack ((A N X class) (i b set) (bound y c set)) #"seq_of A N {y | y = X} /\ (word_below N i /\ b = X) -> bytes_at A i b"
			`(!! opsUse c (sylc (!! seq_total c) anl ,(pth 'anr 'anl))
				(mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) (mEqTrd ,(pth 'anl 'anr 'anr) (opsSym (Lsyl anr (Lsyl (!! bwv_constAt y) (iand ,(pth 'anl 'anl) anr))))))) anr)))
		# a vector of 1 value
		(theorem F bwv_constSeq ((A N X class) (bound y set) (hx "xSet X")) "seq_of A N {y | y = X} -> A = seq_rep X N"
			'(Lmpd (!! iald i (!! iald b (bitrd (ibid (exp (!! bwv_constAt y)) (exp (!! bwv_constBack y c))) (La1i (bicom seq_repAt)))))
				(sylc (!! seq_ext i b) Lid (sylc sxb_repSeq seq_nat (La1i hx)))))
		(theorem F bwv_same64 ((bound y set)) "u40 e. {y | y = u40}" `(ax_mp mEqId (ax_mp ,s64 (!! sx_abI y v Teqeq1))))

		(define of-same '(ax_mp (!! bwv_same64 y) bwv_repOf))
		(theorem F pub bwv_repNil () "seq_rep u40 mz = mz" `(Teqcom (ax_mp (! seq_emptySeq _) (!! bwv_constSeq y ,s64))))
		(theorem F pub bwv_repCons ((N class)) "pNat N -> seq_cons u40 (seq_rep u40 N) = seq_rep u40 (ms N)"
			`(Lsyl (!! bwv_constSeq y ,s64) (sylc ws_consSeq (La1i (!! bwv_same64 y)) ,of-same)))
		(theorem F pub bwv_repRev ((N class)) "pNat N -> w32_rev (seq_rep u40 N) = seq_rep u40 N"
			`(mEqTrd (Lsyl congr_seq_rev (iand ,same (Lsyl ws_lenOf ,of-same))) (Lsyl (!! bwv_constSeq y ,s64) (Lsyl seq_revSeq ,of-same))))
		(theorem F bwv_width64In ((bound t set)) "u40 e. {t | w32_width t}" `(ax_mp (orr (! mEqId u40)) (ax_mp ,s64 (!! sx_abI t v congr_w32_width))))
		(theorem F bwv_shortBits ((N class)) #"pNat N /\ paLT N u10000 -> yb_bits u20 N" '(sylc w32ex_bits32 anl bwv_fits))
		(theorem F bwv_widthsOf ((A N class) (bound t set)) #"seq_of A N {t | w32_width t} /\ paLT N u10000 -> w32_widths A"
			`(iand (mpbird (Lsyl seq_lenCong (Lsyl ws_lenOf anl)) anl)
				(mpbird (Lsyl xBits (iand ,same (Lsyl ws_lenOf anl))) (Lsyl bwv_shortBits (iand (Lsyl seq_nat anl) anr)))))
		(theorem F pub bwv_repWidths ((N class)) #"pNat N /\ paLT N u10000 -> w32_widths (seq_rep u40 N)"
			'(Lsyl (!! bwv_widthsOf t) (iand (Lsyl (ax_mp (!! bwv_width64In t) bwv_repOf) anl) anr)))
		(theorem F pub bwv_repStack ((N class)) #"pNat N /\ paLT N u10000 -> w32_stack (seq_rep u40 N)"
			'(Lsyl bwv_stackOf (iand (Lsyl (ax_mp (ax_mp (orr (! mEqId u40)) bwv_tysIn) bwv_repOf) anl) anr)))
		(theorem F pub bwv_repSig ((N class)) #"pNat N /\ paLT N u10000 -> w32_sigOk (w32_sig (seq_rep u40 N) mz)"
			(puts `((p (Lsyl w32ex_stackSet bwv_repStack)) (r (La1i (xSetN pZeroNat))))
				(λ (lf eqs) (lf '(and (and (= Y (w32_sig p r)) (w32_widths p)) (w32_widths r)) `(iand (iand ,same bwv_repWidths) (La1i w32ex_emptyWidths))))))
		(theorem F pub bwv_catMz ((A class)) "w32_stack A -> w32_cat A mz = A" '(Lsyl sxb_catNilR bwv_stackSeq))
))
