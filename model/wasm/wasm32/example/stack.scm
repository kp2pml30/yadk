(define-library (model wasm wasm32 example stack)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example body) w32ex-nset)
		(prefix (only (logic word lia) F) lia:)
		(prefix (only (model wasm wasm32 example body) F) body:)
		(prefix (only (model wasm wasm32 example i32) F) i32:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/stack"))
		(import-unit F body:F)
		(import-unit F i32:F)
		(import-unit F lia:F)
		(def F w32ex_two () class #"seq_cons u20 (bytes_one u20)")
		(def F w32ex_three () class #"seq_cons u20 w32ex_two")
		(define t (w32ex-nset 32))
		(theorem F pub w32ex_bitsTwo () #"yb_bits u20 u2"
			(proof (lt #"paLT u2 u100000000" (by lia)) (w32ex_bits32 (gd0 (gd1 pZeroNat)) lt)))
		(theorem F w32ex_msOne () #"ms u1 = u2" (proof (by lia)))
		(theorem F w32ex_msTwo () #"yb_bits u20 (ms u2)"
			(proof (lt #"paLT (ms u2) u100000000" (by lia)) (w32ex_bits32 (pSuccNat (gd0 (gd1 pZeroNat))) lt)))
		(theorem F w32ex_twoSeq () #"seq_of w32ex_two u2 seq_univ"
			`(mpbi (seq_lenCong w32ex_msOne) (w32ex_consSeq ,t (w32ex_oneSeq ,t))))
		(theorem F w32ex_typeMember ((bound t set)) #"u20 e. {t | t = mz \/ w32_width t}"
			(let ((eq '(Lsyl Teqeq1 (bi2i mSetEq))))
				`(ax_mp ,t @ !! eximi x @ iand Lid @ mpbird (La1i (!! mBeta t (oreqd ,eq (oreqd ,eq ,eq)))) (orrd (orld Lid)))))
		(theorem F w32ex_pushStack ((S N class) (s #"w32_stack S") (l #"w32_len S = N") (b #"yb_bits u20 (ms N)"))
			#"w32_stack (seq_cons u20 S)"
			(let* ((seq '(ws_consSeq (!! w32ex_typeMember t) (mpbi (seq_lenCong l) (ax_mp s anl))))
					(len `(ws_lenOf ,seq)))
				`(iani (mpbir (seq_lenCong ,len) ,seq) (mpbir (xBits (iani (! mEqId u20) ,len)) b))))
		(theorem F pub w32ex_twoStack () #"w32_stack w32ex_two"
			'(w32ex_pushStack w32ex_i32Stack i32_len (mpbir (xBits (iani (! mEqId u20) w32ex_msOne)) w32ex_bitsTwo)))
		(theorem F pub w32ex_threeStack () #"w32_stack w32ex_three"
			'(w32ex_pushStack w32ex_twoStack (ws_lenOf w32ex_twoSeq) w32ex_msTwo))

		# Both spines contain only u20. Totality supplies the converse at any index in range.
		(theorem F w32ex_only32 ((i b set)) #"bytes_at w32ex_two i b -> b = u20"
			'(!! bytes_catCases j Lid (Lsyl anr (Lsyl (bi1i bytes_oneAt) anr))
				(Lsyl anr (Lsyl (bi1i bytes_oneAt) anrl))))
		(define (uniform s all)
			`(ibii
				(Lsyl (bi2i seq_repAt) (iand (Lsyl anl (seq_bound ,s)) ,all))
				(Lsyl (!! opsUse c (Lsyl (seq_total ,s) anl)
					(mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) (mEqTrd anlr (opsSym (Lsyl ,all anr))))) anr))
					(bi1i seq_repAt))))
		(theorem F w32ex_repX ((X Y N class)) #"X = Y -> seq_rep X N = seq_rep Y N"
			'(!! mAbsCond x @ !! exeqd y @ !! exeqd z @ aneq2d @ aneq2d Teqeq2))
		(theorem F pub w32ex_twoRep () #"w32ex_two = seq_rep u20 u2"
			`(seq_ext w32ex_twoSeq (ax_mp ,t @ !! opsUse x Lid
				(mpbid (Lsyl seq_ofCong (Lsyl w32ex_repX anr)) (La1i (seq_repSeq (gd0 (gd1 pZeroNat)) seq_univAt))))
				(!! ax_gen i @ !! ax_gen b ,(uniform 'w32ex_twoSeq 'w32ex_only32))))
		(theorem F w32ex_popI ((A N K class) (n #"w32_stack N") (k #"w32_stack K") (eq #"A = w32_cat N K"))
			#"w32_pop A N K"
			'(ax_mp tru @ !! xPut p (w32ex_stackSet n) @ iand
				(iand (mpbird (Lsyl w32ex_subLeft anr) (La1i (w32ex_subRefl n))) (La1i k))
				(mEqTrd (La1i eq) (opsSym (sylc ws_appEq anr (La1i mEqId))))))
		(theorem F pub w32ex_popNone ((S class) (s #"w32_stack S")) #"w32_pop S mz S"
			(with-dummies (t) '(w32ex_popI w32ex_emptyStack s (Teqcom (ws_appEmptyL (ax_mp s anl))))))
		(theorem F pub w32ex_pushOne ((S class)) #"w32_cat (bytes_one u20) S = seq_cons u20 S"
			'(ws_catEq mEqId (mEqTr i32_len Tb10) mEqId))
		(theorem F w32ex_threeOnly ((i b set)) #"bytes_at w32ex_three i b -> b = u20"
			'(!! bytes_catCases j Lid (Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)) (Lsyl w32ex_only32 anrl)))
		(theorem F w32ex_catOnly ((i b set)) #"bytes_at (w32_cat w32ex_two (bytes_one u20)) i b -> b = u20"
			'(!! bytes_catCases j Lid (Lsyl w32ex_only32 anr) (Lsyl anr (Lsyl (bi1i bytes_oneAt) anrl))))
		(theorem F w32ex_catTwo () #"w32ex_three = w32_cat w32ex_two (bytes_one u20)"
			(let* ((s `(w32ex_consSeq ,t w32ex_twoSeq))
					(c `(mpbi (seq_lenCong (mEqTr (Taddeq2 Tb10) (Tadd12 (gd0 (gd1 pZeroNat)))))
						(ws_appSeq w32ex_twoSeq (w32ex_oneSeq ,t)))))
				`(seq_ext ,s ,c @ !! ax_gen i @ !! ax_gen b @ bitr4
					,(uniform s 'w32ex_threeOnly)
					,(uniform c 'w32ex_catOnly))))
		(theorem F pub w32ex_popTwo () #"w32_pop w32ex_three w32ex_two (bytes_one u20)"
			'(w32ex_popI w32ex_twoStack w32ex_i32Stack w32ex_catTwo))))
