# Transpiled once from R2.3.2-hello/stage/R1.1.1/elementary.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R1.1.1 elementary)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R1.1.1 byte) F) R1.1.1/byte:)
		(prefix (only (R2.3.2-hello stage R1.1.1 tags) F) R2.3.2-hello/stage/R1.1.1/tags:)
		(prefix (only (R1.1.1 arith laws) F) R1.1.1/arith/laws:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R1.1.1/elementary"))
		(import-unit F R1.1.1/byte:F)
		(import-unit F R2.3.2-hello/stage/R1.1.1/tags:F)
		(import-unit F R1.1.1/arith/laws:F)
		(theorem F word_smallFrom
			((G wff) (A M Z class) (na #"G -> pNat A") (nm #"G -> pNat M") (lt #"G -> paLT A M")
				(ez #"G -> Z = mz"))
			#"G -> paRem (pAdd A Z) M A"
			'(mpbird (Lsyl word_remCongT (mEqTrd (Lsyl Taddeq2 ez) (Dadd02 na))) (word_remSelfD na nm lt)))
		(theorem F word_minusSelfD
			((G wff) (M class) (p z set) (nm #"G -> pNat M") (pW #"G -> word_below M p")
				(zW #"G -> word_below M z") (ez #"G -> z = mz"))
			#"G -> word_subAt M p p z"
			'(iand (iand (iand pW zW) pW) (word_smallFrom (Lsyl indNatCv (Lsyl anl pW)) nm (Lsyl anr pW) ez)))
		(theorem F word_indexZeroD
			((G wff) (i u set) (ni #"G -> finiteNat i") (lt #"G -> paLT i u") (one #"G -> u = ms mz"))
			#"G -> i = mz"
			'(sylc ordLtOne (Lsyl indNatCv ni) (mpbid (Lsyl ordLtCongR one) lt)))
		(theorem F word_sameResidue
			((G wff) (T M A B class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(ra #"G -> paRem T M A") (rb #"G -> paRem T M B"))
			#"G -> A = B"
			'(Lmpd rb @ Lmpd ra @ Lmpd nb @ sylc word_remUnique nm na))
		(theorem F word_offsetAux
			((G wff) (M class) (a i q set) (nm #"G -> pNat M") (ez #"G -> i = mz") (aw #"G -> word_below M a")
				(qw #"G -> word_below M q") (r #"G -> paRem (pAdd a i) M q"))
			#"G -> q =s a"
			'(Lsyl (bi1i mSetEq) @ word_sameResidue nm (Lsyl indNatCv (Lsyl anl qw))
				(Lsyl indNatCv (Lsyl anl aw)) r
				(word_smallFrom (Lsyl indNatCv (Lsyl anl aw)) nm (Lsyl anr aw) ez)))
		(theorem F word_offsetD
			((G wff) (M class) (a i q set) (nm #"G -> pNat M") (ez #"G -> i = mz")
				(h #"G -> word_addAt M a i q"))
			#"G -> q =s a"
			'(word_offsetAux nm ez (Lsyl an3l h) (Lsyl anlr h) (Lsyl anr h)))
		(theorem F word_indexEmptyD
			((G wff) (i u set) (ni #"G -> finiteNat i") (lt #"G -> paLT i u") (one #"G -> u = ms mz"))
			#"G -> zEmpty i"
			(fresh
				'(!! opsUseZero e @ mpbird
					(Lsyl emptyArg
						(Lsyl (bi1i mSetEq)
							(mEqTrd (anwl (word_indexZeroD ni lt one)) (opsSym (Lsyl mZeroBridge anr))))) anr)))))
