# Transpiled once from R2.3.3/yair/sumLaws.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair sumLaws)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair word) F) R2.3.3/yair/word:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/sumLaws"))
		(import-unit F R2.3.3/yair/word:F)
		# The word laws the proof uses, for widths 64, 8 and 1
		(def F sumLaws ((V class)) wff
			#"wLawAddT V c64 /\ wLawAddW V c64 /\ wLawSubT V c64 /\ wLawSubW V c64 /\ wLawNum V c64 cz /\ wLawNum V c64 c1 /\ wLawLtW V c64 /\ wLawSucc V c64 /\ wLawPred V c64 /\ wLawLtOne V c64 /\ wLawSelf V c64 /\ wLawZeroLtOne V c64 /\ wLawOff0 V c64 /\ wLawByte0 V c64 c8 /\ wLawNum V c1 cz /\ wLawNum V c1 c1 /\ wLawBool V /\ wLawZx V c8 c64")))
