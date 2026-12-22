(import (core file) (core main)
	(prefix (only (logic word lia) F) lia:))

(define F (proof-file "bad.mm0"))
(import-unit F lia:F)

(theorem F pub la_b_irrefl ((A class)) #"pNat A -> paLT A A" (proof (by lia)))
(theorem F pub la_b_off ((Y class)) #"pNat Y -> paLT Y u1000 -> paLT (pAdd Y u10) (pAdd u1000 u8)" (proof (by lia)))
(theorem F pub la_b_nat ((A class)) #"paLT A (pAdd A u1)" (proof (by lia)))
(theorem F pub la_b_stale ((A B C class)) #"pNat A -> paLT A B -> paLT B C -> paLT A C" (proof (by lia :cert ((0 1)))))
(theorem F pub la_b_uncertified ((A B C class)) #"pNat A -> paLT A B -> paLT B C -> paLT A C" (proof (by lia)))

(define main (proof-main F))
