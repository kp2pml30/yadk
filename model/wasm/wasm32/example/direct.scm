(define-library (model wasm wasm32 example direct)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-refl w32ex-transport w32ex-nset)
		(only (model wasm wasm32 example program) w32ex-fset w32ex-resultSet)
		(only (model wasm wasm32 example edge) w32ex-labelsSet w32ex-step)
		(only (model wasm wasm32 example execute) w32ex-fetchWits w32ex-fetchEq)
		(prefix (only (model wasm wasm32 example execute) F) execute:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/direct"))
		(import-unit F execute:F)
		(define F (congr-lemmas F '((w32_callEffect 5 #t))))
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define zero (w32ex-refl 'mz))
		(define u (w32ex-refl 'u1))
		(define two (w32ex-refl 'u2))
		(define module (w32ex-refl 'M))
		(define results w32ex-resultSet)
		(define empty '(! seq_emptySeq seq_univ))
		(define (function-at depth)
			(w32ex-transport 'congr_w32_funcAt 'at module u (w32ex-at depth 1)
				(w32ex-pairEq (w32ex-at depth 2) (w32ex-at depth 3))))

		(theorem F pub w32ex_revNil () #"w32_rev mz = mz"
			`(mEqTr (ws_revEqN mEqId ws_lenEmpty) @ mEqTr
				(Teqcom @ ws_takeAll @ seq_revSeq ,empty) ws_takeZero))
		(theorem F w32ex_takeNilEq ((S N M class)) #"N = M -> seq_take S N = seq_take S M"
			'(!! mAbsCond x @ !! exeqd i @ !! exeqd b @ aneq2d @ aneqd (aneq2d ordLtCongR)
				(!! exeqd j @ aneq2d (La1i Lbiid))))
		(theorem F pub w32ex_takeNil () #"w32_takeTyped mz mz mz"
			`(iani (iani (iani (mpbir (seq_lenCong ws_lenEmpty) ,empty)
				(iani (iani pZeroNat (mpbir (bNatCong ws_lenEmpty) pZeroNat))
					(mpbir (noteqi (word_ltCongL ws_lenEmpty))
						(mpbir (noteqi (ordLtCongR (mEqTr (Taddeq2 ws_lenEmpty) (Tadd01 pZeroNat)))) (ordIrrefl pZeroNat)))))
				(Teqcom (mEqTr (ws_revEq (mEqTr (w32ex_takeNilEq ws_lenEmpty) ws_takeZero)) w32ex_revNil)))
				w32ex_emptyTyped))

		(theorem F pub w32ex_tailEffect ((M C class) (c #"xSet C")
				(at #"w32_funcAt M u1 (w32_defined mz mz C) (w32_sig mz (bytes_one u20))"))
			#"w32_callEffect M (w32_returnCall u1) mz mz (bytes_one u20)"
			(let ((j (w32ex-at 3 1)) (p (w32ex-at 3 2)))
				(with-dummies (n)
					`(ax_mp tru ,(w32ex-puts `((j ,one) (p ,z) (r ,results))
						(w32ex-ands
							(w32ex-transport 'xBits 'w32ex_bitsOne (w32ex-refl 'u20) j)
							(w32ex-transport 'congr_w32_sigOk 'w32ex_signature (w32ex-pairEq p 'anr))
							`(opsSym (mEqTrd (Lsyl ws_revEq anr) (La1i (w32ex_revOne ,(w32ex-nset 32)))))
							`(orld ,(w32ex-ands
								`(orrd (iand (opsSym ,(w32ex-pairEq (w32ex-refl 'u4) two j)) ,zero))
								`(!! xPut f ,(w32ex-fset 'c)
									,(w32ex-transport 'congr_w32_funcAt 'at module (w32ex-at 4 1) 'anr
										(w32ex-pairEq (w32ex-at 4 2) (w32ex-at 4 3))))
								`(opsSym (mEqTrd (Lsyl ws_revEq ,p) (La1i w32ex_revNil)))))))))))

		(theorem F w32ex_tailTakeEq ((P A class))
			#"mz = P /\ mz = A -> (w32_takeTyped mz mz mz <-> w32_takeTyped mz P A)"
			(proof (by congr)))
		(theorem F w32ex_tailApply ((M G C class) (g #"xSet G") (c #"xSet C")
				(at #"w32_funcAt M u1 (w32_defined mz mz C) (w32_sig mz (bytes_one u20))"))
			#"w32_callApply M u1 G mz mz mz w32ex_labels w32_afterRequest mz (w32ex_run G C mz)"
			# The function label is also the last label, so the tail case can reuse
			# the request continuation without creating a caller frame.
			(let ((labels (w32ex-refl 'w32ex_labels))
					(label `(xSetP ,one ,results))
					(target (w32ex-refl '(w32ex_run G C mz))))
				`(ax_mp tru ,(w32ex-puts `((f ,(w32ex-fset 'c)) (p ,z) (w ,results) (a ,z))
					(w32ex-ands (function-at 4)
						`(mpbid (Lsyl w32ex_tailTakeEq (iand (opsSym ,(w32ex-at 4 2)) (opsSym anr))) (La1i w32ex_takeNil))
						`(orrd @ iand ,zero @ !! xPut j ,z
							,(w32ex-ands
								'(!! opsUseZero n @ mpbird (Lsyl bFin @ Lsyl (bi1i mSetEq) @ mEqTrd anlr (opsSym (Lsyl mZeroBridge anr))) (Lsyl finiteZero anr))
								`(mEqTrd (mSuccEqd anr) (La1i (mEqTr (Teqcom Tb10) (Teqcom (w32ex_lenOf (w32ex_oneSeq ,label))))))
								(w32ex-transport 'congr_w32_hasAt `(w32ex_atZero ,label) labels 'anr
									(w32ex-pairEq u (w32ex-at 5 3)))
								(w32ex-transport 'congr_w32_invoke '(w32ex_invoke g c at (orl mEqId)) module u
									(w32ex-at 5 4) (w32ex-refl 'G) (w32ex-refl 'w32_afterRequest) zero target))))))))

		(theorem F w32ex_tailApplyEq ((M I G K V L B R H T I0 G0 K0 V0 L0 B0 R0 H0 class))
			#"I = I0 /\ (G = G0 /\ (K = K0 /\ (V = V0 /\ (L = L0 /\ (B = B0 /\ (R = R0 /\ H = H0)))))) -> (w32_callApply M I G K V L B R H T <-> w32_callApply M I0 G0 K0 V0 L0 B0 R0 H0 T)"
			(proof (by congr)))
		(theorem F pub w32ex_directTail ((M G C class) (g #"xSet G") (c #"xSet C")
				(at #"w32_funcAt M u1 (w32_defined mz mz C) (w32_sig mz (bytes_one u20))"))
			#"w32_step M mz (w32ex_run G (seq_cons (w32_returnCall u1) mz) mz) mz (w32ex_run G C mz)"
			(let* ((ins (w32ex-pairs (w32ex-nset 4) (w32ex-nset 2) one))
					(ret (w32ex-pairs (w32ex-nset 2) z))
					(ws (w32ex-fetchWits ins 'g z z z w32ex-labelsSet ret))
					(idx (lambda (j) (w32ex-at 9 j))))
				(with-dummies (j x zz)
					(w32ex-step 5 `(xPairNe ,z)
						`(ax_mp tru ,(w32ex-puts (append ws `((h ,z)))
							`(iand ,(w32ex-fetchEq 8 '(w32ex_run G (seq_cons (w32_returnCall u1) mz) mz) ins empty)
								(orld @ !! xPut i0 ,one @ iand
									(iand (orrd (iand (mEqTrd ,(idx 1) (opsSym ,(w32ex-pairEq (w32ex-refl 'u4) two 'anr))) anlr)) ,zero)
									,(w32ex-transport 'w32ex_tailApplyEq '(w32ex_tailApply g c at) 'anr
										(idx 2) (idx 3) (idx 4) (idx 5) (idx 6) (idx 7) 'anlr)))))))))))
