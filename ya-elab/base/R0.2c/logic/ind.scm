# Transpiled from R0.2c/logic/ind.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2c logic ind)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2c logic rules) F) R0.2c/logic/rules:)
		(prefix (only (base R0.2c binders binders) F) R0.2c/binders/binders:))
	(export F)
	(begin
		(define F (unit "R0.2c/logic/ind.mm1"))
		(import-unit F R0.2c/logic/rules:F)
		(import-unit F R0.2c/binders/binders:F)
		# The invariant is read through its extensional class, not by textual substitution.
		(theorem F indBeta ((t set) (bound x set) (P (wff x)) (A class) (q wff) (h #"x = A -> (P <-> q)"))
			#"t = A -> (t ec. {x | P} <-> q)"
			'(syl5bb bAbsAt @ bitrd (!! aleqd x @ imeq2da @ Lsyl h @ mEqTrd (Lsyl (bi2i mSetEq) anr) anl)
				(La1i @ !! mEval x @ La1i Lbiid)))
		(theorem F indNatCv ((t set)) #"finiteNat t -> pNat t"
			(fresh '(!! put v @ exp @ iand (sylc (bi2d bFin) anl anr) (Lsyl (bi2i mSetEq) anl))))
		(theorem F indNatSelf ((bound v set) (t set)) #"t ec. {v | finiteNat v} <-> finiteNat t"
			(fresh '(!! mBeta v bFin)))
		(theorem F indMeet ((t set) (bound x set) (P (wff x)))
			#"t ec. pAb x P <-> finiteNat t /\ t ec. {x | P}"
			'(bitr bAbsAt @ bitr (!! ralan x) @ aneq (!! mEval x bFin) (bicom bAbsAt)))
		(theorem F piBase ((bound t x set) (P (wff x)) (p0 wff) (h #"x = mz -> (P <-> p0)") (b #"p0"))
			#"zEmpty t -> t ec. pAb x P"
			'(Lsyl (bi2i indMeet) @ iand finiteZero (mpbird (Lsyl (indBeta h) mZeroBridge) (La1i b))))
		(theorem F piStep
			((bound x y t set) (P (wff x)) (py ps (wff y)) (hy #"x = y -> (P <-> py)")
				(hs #"x = ms y -> (P <-> ps)") (s #"pNat y -> py -> ps"))
			#"y ec. pAb x P -> zSucc y t -> t ec. pAb x P"
			'(exp @ Lsyl (bi2i indMeet) @ iand (sylc finiteStep (Lsyl (sylbi indMeet anl) anl) anr)
				(mpbird (Lsyl (indBeta hs) (Lsyl mSuccBridge anr))
					(Lmpd (mpbid (La1i @ indBeta hy mEqId) (Lsyl (sylbi indMeet anr) anl))
						(Lsyl s (Lsyl indNatCv (Lsyl (sylbi indMeet anl) anl)))))))
		(theorem F pub interpInd
			((bound x y set) (A class) (P (wff x)) (p0 pa wff) (py ps (wff y)) (h0 #"x = mz -> (P <-> p0)")
				(ha #"x = A -> (P <-> pa)") (hy #"x = y -> (P <-> py)") (hs #"x = ms y -> (P <-> ps)")
				(b #"p0") (s #"pNat y -> py -> ps"))
			#"pNat A -> pa"
			(fresh
				'(!! eex t @ mpbid (Lsyl (indBeta ha) anr) @ Lsyl (sylbi indMeet anr) @ Lsyl
					(finiteInduction
						(iani (!! ax_gen e @ piBase h0 b) (!! ax_gen y @ !! ax_gen u @ piStep hy hs s))) anl)))
		(theorem F pub interpIndD
			((bound x y set) (G wff) (A class) (P (wff x)) (p0 pa wff) (py ps (wff y))
				(h0 #"x = mz -> (P <-> p0)") (ha #"x = A -> (P <-> pa)") (hy #"x = y -> (P <-> py)")
				(hs #"x = ms y -> (P <-> ps)") (b #"G -> p0") (s #"(G /\ pNat y) -> py -> ps"))
			#"G -> pNat A -> pa"
			'(Lcom12 @ interpInd (imeq2d h0) (imeq2d ha) (imeq2d hy) (imeq2d hs) b
				(exp @ exp @ Lmpd (Lmpd anr anlr) (Lsyl s (iand anr anll)))))))
