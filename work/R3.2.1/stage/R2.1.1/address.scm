# Transpiled once from R3.2.1/stage/R2.1.1/address.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 address)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 model) F) R2.3.2-hello/stage/R1.1.1/model:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/address"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/model:F)
		(def F x_addr ((I class)) class #"pAdd u400000 I")
		(def F x_preimage ((A class) (dummy i set)) class #"pAb i (x_addr i = A)")
		(def F x_offset ((A class)) class #"pThe (x_preimage A)")
		(theorem F x_invAt ((I class) (i set)) #"(pNat I /\ finiteNat i) -> (x_addr i = x_addr I <-> i = I)"
			'(ibid (Lmpd (La1i tu400000) (sylc word_cancel (Lsyl indNatCv anr) anl)) (La1i Taddeq2)))
		(theorem F x_classPEqs ((A B class)) #"A = B -> pEqs A B"
			(fresh '(!! iald i @ a1d @ bitrd (La1i bElCv) @ bitr4d bCEval (La1i bElCv))))
		(theorem F x_setOfPreimage ((I class) (bound i set))
			#"pNat I -> x_preimage (x_addr I) = pAb i (i = I)"
			'(!! mAbsCond i @ ibid (exp @ iand anrl (mpbid (Lsyl x_invAt (iand anl anrl)) anrr))
				(exp @ iand anrl (Lsyl Taddeq2 anrr))))
		(theorem F pub x_offsetAddr ((I class)) #"pNat I -> x_offset (x_addr I) = I"
			(fresh '(Lmpd (Lsyl x_classPEqs (!! x_setOfPreimage i)) (!! pTheid i))))))
