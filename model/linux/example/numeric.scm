# Transpiled once from R2.4.1/examples/numeric.mm1 at de1a375a8958; this is the source
(define-library (model linux example numeric)
	(import (owl toplevel)
		(core file)
		(prefix (only (model linux host admit) F) model/linux/host/admit:))
	(export F)
	(begin
		(define F (unit "model/linux/example/numeric"))
		(import-unit F model/linux/host/admit:F)
		(theorem F hdrOneEq () #"ms mz = u1"
			'(Tsuceq (Teqcom (Tadd01 pZeroNat))))
		(theorem F hdrLt01 () #"paLT mz u1"
			'(gLt pZeroNat (Teqtr (Tadd02 (pSuccNat pZeroNat)) hdrOneEq)))
		(theorem F hdrLt12 () #"paLT u1 u2"
			'(gLt pZeroNat
				(Teqtr (Tadd02 (pSuccNat (gd1 pZeroNat))) (Teqtr (Tsucb1 pZeroNat) (Tb0eq hdrOneEq)))))
		(theorem F hdrFits ((n set)) #"n = u2 -> sys_fits n"
			'(mpbiri sys_fits2 @ aneqd bNatCong word_ltCongL))
		(theorem F hdrBelow ((n set)) #"(finiteNat n /\ n = u2) -> word_below word_mod64 n"
			'(iand anl (Lsyl sys_fitsWord (Lsyl hdrFits anr))))
		(theorem F hdrPositiveShort ((n set)) #"n = u2 -> paLT u1 n"
			'(mpbiri hdrLt12 ordLtCongR))))
