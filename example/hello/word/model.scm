# Transpiled once from R2.3.2-hello/stage/R1.1.1/model.mm1 at ef2e09789300; this is the source
(define-library (example hello word model)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello word laws laws) F) example/hello/word/laws/laws:)
		(prefix (only (logic word power-law) F) logic/word/power-law:)
		(prefix (only (example hello word encoding empty) F) example/hello/word/encoding/empty:)
		(only (example hello word laws laws) word_law))
	(export F)
	(begin
		(define F (unit "example/hello/word/model"))
		(import-unit F example/hello/word/laws/laws:F)
		(import-unit F logic/word/power-law:F)
		(import-unit F example/hello/word/encoding/empty:F)
		(theorem F pub word_sumSafe ((heap asum aret set) (hne #"~ asum =s aret"))
			#"ySafe (sumPc word_V heap asum aret) (sumD asum aret) (sumC word_V heap asum aret)"
			'(sumSafe word_sumLaws hne))
		(theorem F pub word_lawLtZero () #"wLawLtZero word_V c64"
			(mm1-proof
				(word_law '(d z)
					'(Lsyl inot
						(exp
							(sylc absurd (Lsyl ordZeroLeast (word_belowNat (Lsyl word_ltBound64 anr)))
								(mpbid (Lsyl ordLtCongR (Lsyl word_numValue64 anl)) (Lsyl word_ltValue64 anr))))))))
		(theorem F pub word_sumNonvac ((bound c set) (heap asum aret set) (hne #"~ asum =s aret"))
			#"E. c c ec. sumCA word_V (sumPc word_V heap asum aret) (sumD asum aret) (yAt1 aret) heap asum"
			'(sumNonvac word_sumLaws hne word_lawLtZero))))
