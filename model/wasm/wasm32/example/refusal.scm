(define-library (model wasm wasm32 example refusal)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm wasm32 validation) F) model/wasm/wasm32/validation:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/refusal"))
		(import-unit F model/wasm/wasm32/validation:F)
		(import-unit F model/yair/bottom/example:F)

		(theorem F w32ex_startLinked ((M O Q class) (s set))
			#"s ec. wasm32_starts M O Q -> w32_linked M O"
			'(Lsyl anlr @ bi1i @ !! mBeta v @ aneq1d @ aneq1d @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F pub w32ex_unlinkedNoStarts ((M O Q class))
			#"~ w32_linked M O -> wasm32_starts M O Q = mz"
			'(Lsyl (bi2i df_cleq) @ !! iald s @ ibid
				(exp @ sylc absurd anl (Lsyl w32ex_startLinked anr)) (La1i @ absurd mNoBits)))

		(theorem F w32ex_emptyTraces ((I S class)) #"I = mz -> traces I S = mz"
			'(Lsyl (bi2i df_cleq) @ !! iald h @ ibid
				(Lcom12 @ Lsyl
					(!! eex s @ !! eex t @ !! eex x @ !! eex y @ !! eex n @ exp @ sylc absurd (La1i (! mNoBits s))
						(mpbid (Lsyl bCEval anr) (Lsyl anll anl))) (bi1i xTracesAt))
				(La1i @ absurd mNoBits)))
		(theorem F pub w32ex_noStartsNoTraces ((M O H Q class))
			#"wasm32_starts M O Q = mz -> wasm32_traces M O H Q = mz"
			'w32ex_emptyTraces)))
