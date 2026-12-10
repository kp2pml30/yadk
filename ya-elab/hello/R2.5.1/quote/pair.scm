# Transpiled from R2.5.1/quote/pair.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 quote pair)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 source trace) F) R2.5.1/source/trace:))
	(export F)
	(begin
		(define F (unit "R2.5.1/quote/pair.mm1"))
		(import-unit F R2.5.1/source/trace:F)
		# Kuratowski pair as a class term; for set components it is the `zOp` pair
		(def F quote_pair ((A B class) (dummy x y set)) class
			#"{x | A. y (y es. x <-> y = A) \/ A. y (y es. x <-> (y = A \/ y = B))}")
		# `A` denotes a set
		(def F quote_isSet ((A class) (dummy a set)) wff #"E. a a = A")
		(theorem F quote_singleAt ((a x set) (bound y set)) #"upair a a x <-> A. y (y es. x <-> y = a)"
			'(aleqi @ bieq2 @ bitr oridm (bicom mSetEq)))
		(theorem F quote_doubleAt ((a b x set) (bound y set))
			#"upair a b x <-> A. y (y es. x <-> (y = a \/ y = b))"
			'(aleqi @ bieq2 @ oreqi (bicom mSetEq) (bicom mSetEq)))
		(theorem F quote_pairMem ((a b x set)) #"x ec. quote_pair a b <-> upair a a x \/ upair a b x"
			(fresh
				'(clabE @ bitrd (La1i @ oreqi (bicom quote_singleAt) (bicom quote_doubleAt)) @ bitrd
					(oreq1d upCongU) (oreq2d upCongU))))
		(theorem F quote_eqUp ((a b s x set)) #"upair a b s -> (x =s s <-> upair a b x)"
			'(ibid (Lcom12 @ bi2d upCongU) (Lcom12 upUnique)))
		(theorem F quote_upQ ((a b s t p set) (bound x set))
			#"upair a a s /\ upair a b t -> (upair s t p <-> A. x (x es. p <-> upair a a x \/ upair a b x))"
			'(!! aleqd x @ bieq2d @ bitrd (oreq1d (Lsyl quote_eqUp anl)) (oreq2d (Lsyl quote_eqUp anr))))
		(theorem F pub quote_pairOp ((a b p set)) #"zOp a b p <-> p = quote_pair a b"
			(fresh
				'(bitr4
					(ibii (!! eex s @ !! eex t @ impbi quote_upQ)
						(Lmpd (La1i pairExists) @ !! eximd s @ exp @ Lmpd (La1i pairExists) @ !! eximd t @ exp
							@ iand (iand anlr anr) (mpbird (Lsyl quote_upQ (iand anlr anr)) anll)))
					(bitr df_cleq @ aleqi @ bieq mMember quote_pairMem))))
		(theorem F pub quote_pairEq ((A B C D class)) #"A = C -> B = D -> quote_pair A B = quote_pair C D"
			(fresh
				'(exp @ mAbsCond @ bitrd (oreq1d @ !! aleqd y @ bieq2d @ Lsyl Teqeq2 anl)
					(oreq2d @ !! aleqd y @ bieq2d @ bitrd (oreq1d @ Lsyl Teqeq2 anl)
						(oreq2d @ Lsyl Teqeq2 anr)))))
		(theorem F pub quote_pairInj ((a b c d set)) #"quote_pair a b = quote_pair c d -> a =s c /\ b =s d"
			(fresh
				'(!! opsUse p (La1i orderedPairExists) @ sylc opInject anr
					(Lsyl (bi2i quote_pairOp) @ mEqTrd (Lsyl (bi1i quote_pairOp) anr) anl))))
		(theorem F pub quote_setIsSet ((a set)) #"quote_isSet a"
			(fresh '(!! put x (a1d (bi2i mSetEq)) (! mEqId (cv a)))))
		(theorem F pub quote_natIsSet ((A class)) #"pNat A -> quote_isSet A"
			(fresh '(!! opsUseNat x Lid @ Lsyl (!! iex x) anrr)))
		(theorem F pub quote_pairIsSet ((A B class))
			#"quote_isSet A -> quote_isSet B -> quote_isSet (quote_pair A B)"
			(fresh
				'(exp @ !! opsUse a anl @ !! opsUse b (Lsyl anr anl) @ !! opsUse p (La1i orderedPairExists) @
					Lsyl (!! iex p) @ mEqTrd (Lsyl (bi1i quote_pairOp) anr)
					(sylc quote_pairEq (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl)))))
		(theorem F quote_pairInjR ((a b set) (C D class))
			#"quote_isSet C -> quote_isSet D -> quote_pair a b = quote_pair C D -> a = C /\ b = D"
			(fresh
				'(exp @ exp @ !! opsUse c (Lsyl anl anl) @ !! opsUse d (Lsyl anr (Lsyl anl anl)) @ Lmpd
					(Lsyl quote_pairInj @ mEqTrd (Lsyl anr (Lsyl anl anl)) @ sylc quote_pairEq
						(Lsyl Teqcom (Lsyl anr anl)) (Lsyl Teqcom anr)) @ exp @ iand
					(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anl anl)))
					(mEqTrd (Lsyl (bi2i mSetEq) anrr) (Lsyl anr anl)))))
		(theorem F pub quote_pairInjC ((A B C D class))
			#"quote_isSet A -> quote_isSet B -> quote_isSet C -> quote_isSet D -> quote_pair A B = quote_pair C D -> A = C /\ B = D"
			(fresh
				'(exp @ exp @ exp @ exp @ !! opsUse a an4l @ !! opsUse b (Lsyl an3lr anl) @ Lmpd
					(Lmpd (mEqTrd (sylc quote_pairEq (Lsyl anr anl) anr) (Lsyl anr (Lsyl anl anl)))
						(sylc quote_pairInjR (Lsyl anllr (Lsyl anl anl)) (Lsyl anlr (Lsyl anl anl)))) @ exp @
					iand (sylc Teqtr3 (Lsyl anr (Lsyl anl anl)) anrl) (sylc Teqtr3 (Lsyl anr anl) anrr))))))
