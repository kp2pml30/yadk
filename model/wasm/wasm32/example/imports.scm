(define-library (model wasm wasm32 example imports)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-ands w32ex-all w32ex-puts w32ex-zero-set)
		(prefix (only (model wasm wasm32 example small) F) model/wasm/wasm32/example/small:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/imports"))
		(import-unit F model/wasm/wasm32/example/small:F)

		(define z w32ex-zero-set)
		(define sig-set `(xSetP ,z ,z))
		(define import-set `(xSetP ,z (xSetP ,z ,sig-set)))
		(define type-vector-set `(xOneSet ,sig-set))
		(define func-vector-set `(xOneSet ,import-set))
		(define (fst p) `(Lsyl anl ,p))
		(define (snd p) `(Lsyl anr ,p))
		(define (pair-eq a b) `(sylc xPairEq ,a ,b))
		(define (refl c) `(La1i (! mEqId ,c)))
		(define module-wits
			`((y ,type-vector-set) (f ,func-vector-set) (t ,z) (m ,z) (g ,z) (e ,z) (d ,z) (x ,z) (s ,z)))
		(define (module-eq depth)
			`(opsSym ,(foldr (lambda (j p) (pair-eq (w32ex-at depth j) p))
				(w32ex-at depth 9) '(1 2 3 4 5 6 7 8))))
		(define (lift depth thm j) `(Lsyl ,thm ,(w32ex-at depth j)))

		(theorem F w32ex_sigOkEq ((Y Z class) (bound p r set))
			#"Y = Z -> ((E. p E. r (Y = w32_sig p r /\ w32_widths p /\ w32_widths r)) <-> E. p E. r (Z = w32_sig p r /\ w32_widths p /\ w32_widths r))"
			'(!! exeqd p @ !! exeqd r @ aneq1d @ aneq1d Teqeq1))
		(theorem F w32ex_importTypeOk ((Y class) (bound i v set))
			#"Y = bytes_one (w32_sig mz mz) -> A. i A. v (bytes_at Y i v -> w32_sigOk v)"
			'(!! iald i @ !! iald v @ exp @
				mpbird (Lsyl (!! w32ex_sigOkEq p r) @ Lsyl anr @ Lsyl (bi1i bytes_oneAt) @ mpbid (Lsyl seq_edgeCong anl) anr)
				(La1i w32ex_emptySig)))

		(theorem F w32ex_importTypes ((Y class)) #"Y = bytes_one (w32_sig mz mz) -> w32_list Y"
			`(Lmpd (La1i w32ex_bitsOne) @ Lsyl w32ex_listOf @
				mpbird (Lsyl seq_ofCong Lid) (La1i (w32ex_oneSeq ,sig-set))))

		(theorem F w32ex_importTypeAt ((Y I X class))
			#"Y = bytes_one (w32_sig mz mz) /\ I = mz /\ X = w32_sig mz mz -> w32_hasAt Y I X"
			`(!! xPut i ,z @ !! xPut v ,sig-set @ iand
				(iand (mEqTrd anlr (opsSym (Lsyl anlr anll))) (mEqTrd anr (opsSym (Lsyl anr anll))))
				(mpbird (Lsyl seq_edgeCong (Lsyl anll anll)) (Lsyl (bi2i bytes_oneAt) (iand anlr anr)))))

		# The import section row is singleton, and its type index resolves in the type section.
		(theorem F w32ex_importRow ((Y A class) (bound i f m n j y set))
			#"Y = bytes_one (w32_sig mz mz) /\ A = bytes_one (w32_import mz mz mz) -> A. i A. f (bytes_at A i f -> E. m E. n E. j E. y (f = w32_import m n j /\ yb_bits u20 j /\ w32_hasAt Y j y))"
			`(!! iald i @ !! iald f @ exp
				,(w32ex-puts `((m ,z) (n ,z) (j ,z) (y ,sig-set))
					(let* ((p (w32ex-up 4)) (module `(Lsyl anl ,p))
							(m (w32ex-at 4 1)) (n (w32ex-at 4 2)) (j (w32ex-at 4 3)) (y (w32ex-at 4 4))
							(hit `(Lsyl anr @ Lsyl (bi1i bytes_oneAt) @ mpbid (Lsyl seq_edgeCong ,(snd module)) ,(snd p))))
						(w32ex-ands
							`(mEqTrd ,hit (opsSym ,(pair-eq (refl 'mz) (pair-eq j (pair-eq m n)))))
							`(mpbird (Lsyl xBits (iand ,(refl 'u20) ,j)) (La1i w32ex_bitsZero))
							`(Lsyl w32ex_importTypeAt ,(w32ex-ands (fst module) j y)))))))

		(theorem F w32ex_importFuncs ((M Y V class))
			#"Y = bytes_one (w32_sig mz mz) /\ V = bytes_one (w32_import mz mz mz) -> w32_funcsOk M Y V"
			(with-dummies (p r l c) (w32ex-puts `((a ,func-vector-set) (b ,z))
				(let* ((av 'anlr) (bv 'anr) (ctx (w32ex-up 2))
						(sa `(mpbird (Lsyl seq_ofCong ,av) (La1i (w32ex_oneSeq ,import-set))))
						(cat `(mEqTrd (sylc ws_appEq ,(refl 'a) ,bv) (Lsyl ws_appEmptyR ,sa))))
					(w32ex-ands
						`(mEqTrd ,(snd ctx) (opsSym (mEqTrd ,cat ,av)))
						`(Lmpd (La1i w32ex_bitsOne) (Lsyl w32ex_listOf ,sa))
						`(Lsyl w32ex_emptyListEq ,bv)
						`(Lsyl (!! w32ex_importRow i f m n j y) (iand ,(fst ctx) ,av))
						(w32ex-all '(i f) `(Lsyl w32ex_emptyAt ,bv)))))))

		# Name the unused alternatives' binders so disjunction introduction leaves no metavariables.
		(theorem F w32ex_noResources ((T M class) (bound n l h set))
			#"T = mz /\ M = mz -> (T = mz \/ E. n (T = w32_some n /\ yb_bits u20 n)) /\ (M = mz \/ E. l E. h (M = w32_limits l h /\ w32_limitsOk l h))"
			'(iand (Lsyl orl anl) (Lsyl orl anr)))
		(theorem F w32ex_noStart ((M S class) (bound i f set))
			#"S = mz -> (S = mz \/ E. i E. f (S = w32_some i /\ yb_bits u20 i /\ w32_funcAt M i f (w32_sig mz mz)))"
			'(Lsyl orl Lid))
		(theorem F w32ex_noInvoke ((M R class) (bound i a v p w set))
			#"R = mz -> (R = mz \/ E. i E. a E. v E. p E. w (R = w32_request i a /\ w32_funcAt M i v (w32_sig p w) /\ w32_typed a p))"
			'(Lsyl orl Lid))

		(theorem F pub w32ex_missingValid () #"wasm32_valid w32ex_missing"
			`(ax_mp tru ,(w32ex-puts module-wits
				(w32ex-ands (module-eq 9)
					(lift 9 'w32ex_importTypes 1)
					(lift 9 '(!! w32ex_importTypeOk i v) 1)
					`(Lsyl w32ex_importFuncs (iand ,(w32ex-at 9 1) ,(w32ex-at 9 2)))
					`(Lsyl (!! w32ex_noResources n l h) (iand ,(w32ex-at 9 3) ,(w32ex-at 9 4)))
					(lift 9 'w32ex_emptyGlobals 5) (lift 9 'w32ex_emptyElems 6)
					(lift 9 'w32ex_emptyData 7) (lift 9 'w32ex_emptyExports 8)
					`(Lsyl (!! w32ex_noStart i1 f1) ,(w32ex-at 9 9))))))

		(theorem F pub w32ex_missingRequestOk () #"w32_requestOk w32ex_missing mz"
			`(ax_mp tru ,(w32ex-puts (append module-wits `((r ,z)))
				(w32ex-ands (module-eq 10)
					'(Lsyl w32ex_emptyRequest (iand (La1i (! mEqId mz)) anr))
					'(Lsyl (!! w32ex_noInvoke i a v p w) anr)))))))
