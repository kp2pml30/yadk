# Transpiled from R0.2b/infinity/identify.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b infinity identify)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b infinity diagonal) F) R0.2b/infinity/diagonal:))
	(export F)
	(begin
		(define F (unit "R0.2b/infinity/identify.mm1"))
		(import-unit F R0.2b/infinity/diagonal:F)
		(def F local finiteC ((dummy n set)) class #"{n | finiteNat n}")
		(def F local natC ((dummy n set)) class #"{n | zNat n}")
		(theorem F finiteCEq ((n m set)) #"n =s m -> (finiteNat n <-> finiteNat m)"
			(fresh '(!! exeqd C @ aneqd elemEq (!! aleqd I @ imeq2d elemEq))))
		(theorem F natCEq ((n m set)) #"n =s m -> (zNat n <-> zNat m)"
			(fresh '(!! aleqd D @ imeq2d elemEq)))
		(theorem F finiteCAt ((n set)) #"n ec. finiteC <-> finiteNat n"
			(fresh '(!! foldBeta m finiteCEq)))
		(theorem F natCAt ((n set)) #"n ec. natC <-> zNat n"
			(fresh '(!! foldBeta m natCEq)))
		(theorem F finiteCInd () #"zIndC finiteC"
			(fresh
				'(iani (!! ax_gen z @ Lsyl (bi2i finiteCAt) finiteZero)
					(!! ax_gen a @ !! ax_gen b @ syl6 (bi2i finiteCAt) @ Lsyl finiteStep (bi1i finiteCAt)))))
		(theorem F natCInd () #"zIndC natC"
			(fresh
				'(iani (!! ax_gen z @ Lsyl (bi2i natCAt) naturalZero)
					(!! ax_gen a @ !! ax_gen b @ syl6 (bi2i natCAt) @ Lsyl (Lcom12 naturalStep) (bi1i natCAt)))))
		(theorem F omegaIndSet ((O set)) #"zOmega O -> zInd O"
			(fresh
				'(iand (!! iald z @ syl5 naturalZero (bi2d (!! eal z)))
					(!! iald a @ !! iald b @ exp @ exp @ mpbird (Lsyl (!! eal b) anll) @ Lmpd
						(sylc (bi1d (!! eal a)) anll anlr) (Lsyl naturalStep anr)))))
		(theorem F pub finiteIffNatural ((bound n set)) #"finiteNat n <-> zNat n"
			(fresh
				'(ibii (Lsyl (bi1i natCAt) (finiteInduction natCInd))
					(!! eex O (syl6 (bi1i finiteCAt) @ Lsyl (mpi finiteCInd omegaInduction) omegaIndSet)
						omegaExists))))
		(theorem F pub omegaFinite ((O set) (bound n set)) #"zOmega O -> (n es. O <-> finiteNat n)"
			'(syl6bbr finiteIffNatural eal))))
