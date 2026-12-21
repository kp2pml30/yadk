# Transpiled once from R1.1.1/model.mm1 at a6fb92bbe262; this is the source
(define-library (example sum model)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example sum laws laws) F) example/sum/laws/laws:)
		(prefix (only (logic word power-law) F) logic/word/power-law:)
		(prefix (only (example sum encoding empty) F) example/sum/encoding/empty:)
		(only (example sum laws laws) word_law))
	(export F)
	(begin
		(define F (unit "example/sum/model"))
		(import-unit F example/sum/laws/laws:F)
		(import-unit F logic/word/power-law:F)
		(import-unit F example/sum/encoding/empty:F)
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
