(define-library (model wasm wasm32 example illtyped)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-ands w32ex-puts w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairEq w32ex-refl w32ex-transport)
		(only (model wasm wasm32 example program) w32ex-fset w32ex-resultSet w32ex-sigSet)
		(prefix (only (model wasm wasm32 example empty_arity) F) empty_arity:)
		(prefix (only (model wasm wasm32 example empty_invert) F) empty_invert:)
		(prefix (only (model wasm wasm32 example edge) F) edge:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/illtyped"))
		(import-unit F empty_arity:F)
		(import-unit F empty_invert:F)
		(import-unit F edge:F)
		(def F w32ex_ill () class #"w32ex_single mz mz")
		(define z w32ex-zero-set)
		(define fn (w32ex-fset z))
		(define sq `(w32ex_oneSeq ,fn))
		(theorem F pub w32ex_illFunctions ((bound i f m n j y p r l c set))
			#"bytes_one (w32_defined mz mz mz) = w32_cat mz (bytes_one (w32_defined mz mz mz)) /\ w32_list mz /\ w32_list (bytes_one (w32_defined mz mz mz)) /\ (A. i A. f (bytes_at mz i f -> E. m E. n E. j E. y (f = w32_import m n j /\ yb_bits u20 j /\ w32_hasAt (bytes_one (w32_sig mz (bytes_one u20))) j y))) /\ A. i A. f (bytes_at (bytes_one (w32_defined mz mz mz)) i f -> E. j E. p E. r E. l E. c ( f = w32_defined j l c /\ yb_bits u20 j /\ w32_hasAt (bytes_one (w32_sig mz (bytes_one u20))) j (w32_sig p r) /\ w32_widths l /\ w32_list c))"
			(let* ((j (w32ex-at 5 1)) (p (w32ex-at 5 2)) (r (w32ex-at 5 3))
					(hit `(Lsyl anr (Lsyl (bi1i bytes_oneAt) ,(w32ex-up 5)))))
				`(iani (iani (iani (iani (Teqcom (ws_appEmptyL ,sq)) w32ex_emptyList)
					(w32ex_listOf ,sq w32ex_bitsOne)) (!! ax_gen i @ !! ax_gen f @ absurd bytes_emptyAt))
					(!! ax_gen i @ !! ax_gen f ,(w32ex-puts `((j ,z) (p ,z) (r ,w32ex-resultSet) (l ,z) (c ,z))
						(w32ex-ands
							`(mEqTrd ,hit (opsSym ,(w32ex-pairEq (w32ex-refl 'u1) j 'anlr 'anr)))
							(w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) j)
							(w32ex-transport 'congr_w32_hasAt `(w32ex_atZero ,w32ex-sigSet)
								(w32ex-refl '(bytes_one (w32_sig mz (bytes_one u20)))) j (w32ex-pairEq p r))
							(w32ex-transport 'congr_w32_widths 'w32ex_emptyWidths 'anlr) '(Lsyl w32ex_emptyListEq anr)))))))
		(theorem F w32ex_illLimits () #"w32_limitsOk mz mz"
			`(iani (iani (iani pZeroNat pZeroNat) (ordIrrefl pZeroNat)) (ordZeroLeast ,(lia-nat 65536))))
		(theorem F pub w32ex_illSections ((bound i v set))
			#"w32_list (bytes_one (w32_sig mz (bytes_one u20))) /\ (A. i A. v (bytes_at (bytes_one (w32_sig mz (bytes_one u20))) i v -> w32_sigOk v)) /\ w32_resourcesOk mz (w32_limits mz mz) /\ w32_globalsOk mz /\ w32_elemsOk mz (bytes_one (w32_defined mz mz mz)) mz /\ w32_dataOk (w32_limits mz mz) mz /\ w32_exportsOk (bytes_one (w32_defined mz mz mz)) mz (w32_limits mz mz) mz (bytes_one (w32_export mz mz mz)) /\ w32_startOk w32ex_ill mz"
			(with-dummies (j f)
				`(iani (iani (iani (iani (iani (iani (iani
					(w32ex_listOf (w32ex_oneSeq ,w32ex-sigSet) w32ex_bitsOne) (!! w32ex_types i v mEqId))
					(w32ex_memoryResource w32ex_illLimits)) (w32ex_emptyGlobals mEqId)) (w32ex_emptyElems mEqId))
					(w32ex_emptyData mEqId)) (w32ex_exports ,fn (w32ex_atZero ,fn) (iani mEqId mEqId))) (orl mEqId))))
		(theorem F pub w32ex_illLinked () #"w32_linked w32ex_ill mz" `(w32ex_singleLinked ,z pZeroNat))
		(theorem F pub w32ex_illRequest () #"w32_requestOk w32ex_ill w32ex_query" `(w32ex_singleRequest ,z pZeroNat))
		(theorem F pub w32ex_illInvalid () #"~ wasm32_valid w32ex_ill"
			'(mt w32ex_singleBodyRequired w32ex_emptyBodyBad))
		(theorem F w32ex_startValid ((M O Q class) (s set)) #"s ec. wasm32_starts M O Q -> wasm32_valid M"
			'(Lsyl anllr @ bi1i @ !! mBeta v @ aneq1d @ aneq1d @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F pub w32ex_illNoStarts () #"wasm32_starts w32ex_ill mz w32ex_query = mz"
			'(ax_mp w32ex_illInvalid @ Lsyl (bi2i df_cleq) @ !! iald s @ ibid
				(exp @ sylc absurd anl (Lsyl w32ex_startValid anr)) (La1i @ absurd mNoBits)))
		(theorem F pub w32ex_illNoTraces ((H class)) #"wasm32_traces w32ex_ill mz H w32ex_query = mz"
			'(ax_mp w32ex_illNoStarts w32ex_noStartsNoTraces))))
