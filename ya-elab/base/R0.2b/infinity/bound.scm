# Transpiled from R0.2b/infinity/bound.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b infinity bound)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library finite) F) R0.2b/library/finite:))
	(export F)
	(begin
		(define F (unit "R0.2b/infinity/bound.mm1"))
		(import-unit F R0.2b/library/finite:F)
		(def F local finiteSet ((D set) (dummy n set)) wff #"A. n (n es. D <-> finiteNat n)")
		(theorem F finiteSetAt ((D set) (bound n set)) #"finiteSet D -> (n es. D <-> finiteNat n)"
			'eal)
		(theorem F finiteSetInd ((D set)) #"finiteSet D -> zInd D"
			(fresh
				'(iand (!! iald z @ syl5 finiteZero (bi2d finiteSetAt))
					(!! iald a @ !! iald b @ exp @ exp @ mpbird (Lsyl finiteSetAt anll) @ Lmpd anr
						(Lsyl finiteStep (sylc (bi1d finiteSetAt) anll anlr))))))
		(theorem F pub omegaFromBound ((B set) (bound n O set))
			#"A. n (finiteNat n -> n es. B) -> E. O zOmega O"
			(fresh
				'(!! eex D
					(syl6 (!! omegaFromInductive D O) @ syl6 finiteSetInd @ !! al2imi n @ Lcom12 @ Lsyl
						(Lcom12 bitr) bian1a) (! separate B D n (finiteNat n)))))
		(theorem F rangeBound ((B D set) (bound v n set) (p (wff v n)))
			#"A. n (n es. D <-> E. v (v es. B /\ p)) -> A. n (finiteNat n -> E. v (v es. B /\ p)) -> A. n (finiteNat n -> n es. D)"
			'(al2imi @ Lsyl Limim2 Lbi2))
		(theorem F pub omegaFromCodes ((B set) (bound v n t O set) (p (wff v n)))
			#"A. v E. t A. n (p -> n =s t) -> A. n (finiteNat n -> E. v (v es. B /\ p)) -> E. O zOmega O"
			(fresh '(Lsyl (!! eex t @ syl6 (!! omegaFromBound n O) rangeBound) (! ax_rep t v n B p))))))
