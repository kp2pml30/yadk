# What exported recursive functions and typing theorems stand on: base, the recursion (SX rec sx) and
# the encoding (SX enc enc)
(define-library (SX export rec)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX export base) F) SX/export/base:)
		(prefix (only (SX rec sx) F) SX/rec/sx:))
	(export F)
	(begin
		(define F (unit "SX/export/rec"))
		(import-unit F SX/export/base:F)
		(import-unit F SX/rec/sx:F)
		(theorem F pub sxx_ltTr ((A B C class)) #"pNat A /\ paLT A B -> pNat B /\ paLT B C -> pNat A /\ paLT A C"
			'(exp (iand (Lsyl anl anl) (Lmpd (Lsyl anr anr) (Lmpd (Lsyl anr anl) (Lsyl ordTrans (Lsyl anl anl)))))))
		# the values of Nat+
		(def F sxx_natP ((dummy x set)) class #"{x | sx_isNat x /\ ~ x = sx_Z}")
		(theorem F pub sxx_natPI ((X class)) #"sx_isNat X -> ~ X = sx_Z -> X e. sxx_natP"
			'(exp (sylc (!! sx_abI x v (aneqd sx_indCong (noteqd Teqeq1))) (Lsyl sx_indSet anl) Lid)))
		(theorem F pub sxx_natPE1 ((X class)) #"X e. sxx_natP -> sx_isNat X"
			'(Lsyl anl (!! sx_abE x v (aneqd sx_indCong (noteqd Teqeq1)))))
		(theorem F pub sxx_natPE2 ((X class)) #"X e. sxx_natP -> ~ X = sx_Z"
			'(Lsyl anr (!! sx_abE x v (aneqd sx_indCong (noteqd Teqeq1)))))
		# the induction hypothesis at a call t of x
		(theorem F pub sxx_ihAt ((bound z w set) (G wff) (L P t class) (x set)
				(h1 #"G -> A. z (iterEdge z x L -> z ec. P)") (h2 #"G -> w = t -> iterEdge w x L") (h3 #"G -> ws_isSet t"))
			#"G -> t e. P"
			'(Lmpd h3 (!! eximd w (exp (iand anr
				(Lmpd (sylc h2 anl anr) (Lsyl (! get z w _ _ (bi1d (imeqd edgeL ws_elCong))) (Lsyl h1 anl))))))))))
