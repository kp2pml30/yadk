# Transpiled from M-hello.1/compose/result.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello M-hello.1 compose result)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R3.2.1 r321) F) R3.2.1/r321:))
	(export F)
	(begin
		(define F (unit "M-hello.1/compose/result.mm1"))
		(import-unit F R3.2.1/r321:F)
		# Compiler result `Error`
		(def F cp_error ((dummy z set)) class #"{z | z = quote_pair mz mz}")
		# Compiler result `Ok Y`: every element `y` of the octet graph `Y`, tagged as `<1, y>`
		(def F cp_ok ((Y class) (dummy y z set)) class #"{z | E. y (y ec. Y /\ z = quote_pair u1 y)}")
		# The compiler: lower (R3.2.1), then write (R3.3.1). `Ok` of the ELF image for a supported block, `Error` otherwise
		(def F cp_compile ((M D G L X class)) class
			#"wr_ite (lw_ok M D G L X) (cp_ok (lw_image D G L X)) cp_error")
		(theorem F cpR_errEl ((z set)) #"z ec. cp_error <-> z = quote_pair mz mz"
			(fresh '(!! mBeta x @ Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F cpR_okEl ((z set) (Y class) (bound y set))
			#"z ec. cp_ok Y <-> E. y (y ec. Y /\ z = quote_pair u1 y)"
			(fresh '(!! mBeta x @ !! exeqd y @ aneq2d @ Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F cpR_pairSet ((y set) (bound z set)) #"E. z z = quote_pair u1 y"
			'(quote_pairIsSet lwC_oSet quote_setIsSet))
		(theorem F cp_okNe ((Y class)) #"~ cp_ok Y = cp_error"
			(fresh
				'(mt
					(!! opsUse z (La1i @ quote_pairIsSet lwC_zSet lwC_zSet) @ !! opsUse y
						(Lsyl (bi1i cpR_okEl) @ mpbird (Lsyl tagElt anl) (Lsyl (bi2i cpR_errEl) anr)) @ Lsyl
						anl @ Lsyl (lwL_pairInjS lwC_zSet lwC_zSet lwC_oSet quote_setIsSet) @ sylc Teqtr3
						(Lsyl anr anl) anrr) lwT_ne01)))
		(theorem F cpR_okSub ((Y W class) (bound y set)) #"cp_ok Y = cp_ok W -> y ec. Y -> y ec. W"
			(fresh
				'(exp @ !! opsUse z (La1i cpR_pairSet) @ !! opsUse v
					(Lsyl (bi1i cpR_okEl) @ mpbid (Lsyl tagElt anll) @ Lsyl (bi2i cpR_okEl) @ Lsyl (!! iex y)
						@ iand anlr anr) @ mpbird
					(Lsyl wrOff_ecEq @ Lsyl (bi1i mSetEq) @ Lsyl anr @ Lsyl
						(lwL_pairInjS lwC_oSet quote_setIsSet lwC_oSet quote_setIsSet) @ sylc Teqtr3
						(Lsyl anr anl) anrr) anrl)))
		(theorem F cp_okInj ((Y W class)) #"cp_ok Y = cp_ok W -> Y = W"
			(fresh '(Lsyl (bi2i df_cleq) @ !! iald y @ ibid (!! cpR_okSub y) (Lsyl (!! cpR_okSub y) Teqcom))))
		(theorem F cpR_okCong ((A B class)) #"A = B -> cp_ok A = cp_ok B"
			(fresh '(mAbsCond @ !! exeqd y @ aneq1d tagElt)))
		(theorem F cpR_compT ((M D G L X class))
			#"lw_ok M D G L X -> cp_compile M D G L X = cp_ok (lw_image D G L X)"
			'wr_iteT)
		(theorem F cpR_compF ((M D G L X class)) #"~ lw_ok M D G L X -> cp_compile M D G L X = cp_error"
			'wr_iteF)
		# `compile` returns `Ok Y` exactly for a supported block, and `Y` is then its lowered and written image
		(theorem F pub cp_okIff ((M D G L X Y class))
			#"cp_compile M D G L X = cp_ok Y <-> lw_ok M D G L X /\ Y = lw_image D G L X"
			'(ibii
				(casesd (exp @ iand anr @ Lsyl cp_okInj @ sylc Teqtr3 anl (Lsyl cpR_compT anr))
					(exp @ Lsyl (ax_mp cp_okNe absurd) @ sylc Teqtr3 anl (Lsyl cpR_compF anr)))
				(mEqTrd (Lsyl cpR_compT anl) (Lsyl cpR_okCong @ Lsyl Teqcom anr))))
		# `compile` returns `Error` exactly for an unsupported block
		(theorem F pub cp_errorIff ((M D G L X class))
			#"cp_compile M D G L X = cp_error <-> ~ lw_ok M D G L X"
			'(ibii (mtd (La1i cp_okNe) @ exp @ sylc Teqtr3 (Lsyl cpR_compT anr) anl) cpR_compF))
		# The result is `Error` or `Ok` of the image
		(theorem F pub cp_total ((M D G L X class))
			#"cp_compile M D G L X = cp_error \/ cp_compile M D G L X = cp_ok (lw_image D G L X)"
			'(cases (Lsyl orr cpR_compT) (Lsyl orl cpR_compF)))
		# An accepted block (R2.5.1) is rejected exactly when 120 + 42 k + 22 + |D| > 2^31 for its k statements
		(theorem F pub cp_errorSize ((M D G L X class))
			#"quote_accepted M D G L X -> (cp_compile M D G L X = cp_error <-> ~ paLT (pAdd x_elf78 (pAdd (pAdd (pMul (lw_len L) lw_42) lw_22) (x_len D))) (ms u80000000))"
			'(syl5bb cp_errorIff @ noteqd lw_okIff))
		# A block that R2.5.1 does not accept is rejected
		(theorem F pub cp_errorUnaccepted ((M D G L X class))
			#"~ quote_accepted M D G L X -> cp_compile M D G L X = cp_error"
			'(Lsyl cpR_compF @ ax_mp anl con3))))
