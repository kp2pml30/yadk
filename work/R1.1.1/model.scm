# Transpiled once from R1.1.1/model.mm1 at a6fb92bbe262; this is the source
(define-library (R1.1.1 model)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R1.1.1 laws laws) F) R1.1.1/laws/laws:)
		(prefix (only (R1.1.1 powproof proof) F) R1.1.1/powproof/proof:)
		(prefix (only (R1.1.1 encoding empty) F) R1.1.1/encoding/empty:)
		(only (R1.1.1 laws laws) word_law))
	(export F)
	(begin
		(define F (unit "R1.1.1/model"))
		(import-unit F R1.1.1/laws/laws:F)
		(import-unit F R1.1.1/powproof/proof:F)
		(import-unit F R1.1.1/encoding/empty:F)
		(theorem F pub word_sumSafe ((asum aret set) (hne #"~ asum =s aret"))
			#"ySafe (sumPc word_V asum aret) (sumD asum aret) (sumC word_V asum aret)"
			'(sumSafe word_sumLaws hne))
		(theorem F pub word_lawLtZero () #"wLawLtZero word_V c64"
			(mm1-proof
				(word_law '(d z)
					'(Lsyl inot
						(exp
							(sylc absurd (Lsyl ordZeroLeast (word_belowNat (Lsyl word_ltBound64 anr)))
								(mpbid (Lsyl ordLtCongR (Lsyl word_numValue64 anl)) (Lsyl word_ltValue64 anr))))))))
		(theorem F pub word_sumNonvac ((bound c set) (asum aret set) (hne #"~ asum =s aret"))
			#"E. c c ec. sumCA word_V (sumPc word_V asum aret) (sumD asum aret) asum"
			'(sumNonvac word_sumLaws hne word_lawLtZero))))
