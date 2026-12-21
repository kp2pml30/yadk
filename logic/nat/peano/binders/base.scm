# Transpiled once from R0.2c/binders/base.mm1 at 4f711e0a82fc; this is the source
(define-library (logic nat peano binders base)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat finite) F) logic/nat/finite:)
		(prefix (only (logic nat numeral bridge) F) logic/nat/numeral/bridge:))
	(export F)
	(begin
		(define F (unit "logic/nat/peano/binders/base"))
		(import-unit F logic/nat/finite:F)
		(import-unit F logic/nat/numeral/bridge:F)
		(def F pNat ((A class) (dummy n set)) wff #"E. n (finiteNat n /\ n = A)")
		(def F pAll ((bound x set) (P (wff x))) wff #"A. x (finiteNat x -> P)")
		(def F pEx ((bound x set) (P (wff x))) wff #"~(pAll x (~P))")
		(def F pSb ((A class) (bound x set) (P (wff x)) (dummy y set)) wff
			#"pAll y (y = A -> pAll x (x = y -> P))")
		(def F pAb ((bound x set) (P (wff x))) class #"{x | finiteNat x /\ P}")
		(def F pEl ((A C class)) wff #"A e. C")
		(def F pEqs ((A B class) (dummy x set)) wff #"pAll x (pEl x A <-> pEl x B)")))
