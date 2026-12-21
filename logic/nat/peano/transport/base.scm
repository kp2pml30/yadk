# Transpiled once from R0.2c/transport/base.mm1 at 4f711e0a82fc; this is the source
(define-library (logic nat peano transport base)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat peano transport class) F) logic/nat/peano/transport/class:)
		(prefix (only (logic nat peano ops ops) F) logic/nat/peano/ops/ops:))
	(export F)
	(begin
		(define F (unit "logic/nat/peano/transport/base"))
		(import-unit F logic/nat/peano/transport/class:F)
		(import-unit F logic/nat/peano/ops/ops:F)
		(def F Tb0 ((A class)) class #"pAdd A A")
		(def F Tb1 ((A class)) class #"ms (Tb0 A)")
		(theorem F Tb0Nat ((A class)) #"pNat A -> pNat (Tb0 A)"
			'(sylc pAddNat Lid Lid))
		(theorem F Tb0eq ((A B class)) #"A = B -> Tb0 A = Tb0 B"
			'(sylc pAddEq Lid Lid))
		(theorem F Tb1eq ((A B class)) #"A = B -> Tb1 A = Tb1 B"
			'(Lsyl Tsuceq Tb0eq))
		(theorem F Taddeq1 ((A B C class)) #"A = B -> pAdd A C = pAdd B C"
			'(sylc pAddEq Lid (La1i mEqId)))
		(theorem F Taddeq2 ((A B C class)) #"B = C -> pAdd A B = pAdd A C"
			'(sylc pAddEq (La1i mEqId) Lid))
		(theorem F Tmuleq1 ((A B C class)) #"A = B -> pMul A C = pMul B C"
			'(sylc pMulEq Lid (La1i mEqId)))
		(theorem F Tmuleq2 ((A B C class)) #"B = C -> pMul A B = pMul A C"
			'(sylc pMulEq (La1i mEqId) Lid))
		(theorem F Taddeq2d ((G wff) (A B C class) (h #"G -> B = C")) #"G -> pAdd A B = pAdd A C"
			'(Lsyl Taddeq2 h))
		(theorem F Tmuleq2d ((G wff) (A B C class) (h #"G -> B = C")) #"G -> pMul A B = pMul A C"
			'(Lsyl Tmuleq2 h))
		(theorem F Taddeqd ((G wff) (A B C D class) (h #"G -> A = B") (k #"G -> C = D"))
			#"G -> pAdd A C = pAdd B D"
			'(sylc pAddEq h k))
		(theorem F Tadd0 ((A class) (h #"pNat A")) #"pAdd A mz = A"
			'(pAdd0 h))
		(theorem F Tmul0 ((A class) (h #"pNat A")) #"pMul A mz = mz"
			'(pMul0 h))))
