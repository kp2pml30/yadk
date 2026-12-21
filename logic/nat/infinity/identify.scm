# Transpiled once from R0.2b/infinity/identify.mm1 at 4f711e0a82fc; this is the source
(define-library (logic nat infinity identify)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat infinity diagonal) F) logic/nat/infinity/diagonal:))
	(export F)
	(begin
		(define F (unit "logic/nat/infinity/identify"))
		(import-unit F logic/nat/infinity/diagonal:F)
		(def F local finiteC ((dummy n set)) class #"{n | finiteNat n}")
		(def F local natC ((dummy n set)) class #"{n | zNat n}")
		(theorem F finiteCEq ((n m set)) #"n =s m -> (finiteNat n <-> finiteNat m)"
			'(!! exeqd C @ aneqd elemEq (!! aleqd I @ imeq2d elemEq)))
		(theorem F natCEq ((n m set)) #"n =s m -> (zNat n <-> zNat m)"
			'(!! aleqd D @ imeq2d elemEq))
		(theorem F finiteCAt ((n set)) #"n ec. finiteC <-> finiteNat n"
			'(!! foldBeta m finiteCEq))
		(theorem F natCAt ((n set)) #"n ec. natC <-> zNat n"
			'(!! foldBeta m natCEq))
		(theorem F finiteCInd () #"zIndC finiteC"
			'(iani (!! ax_gen z @ Lsyl (bi2i finiteCAt) finiteZero)
				(!! ax_gen a @ !! ax_gen b @ syl6 (bi2i finiteCAt) @ Lsyl finiteStep (bi1i finiteCAt))))
		(theorem F natCInd () #"zIndC natC"
			'(iani (!! ax_gen z @ Lsyl (bi2i natCAt) naturalZero)
				(!! ax_gen a @ !! ax_gen b @ syl6 (bi2i natCAt) @ Lsyl (Lcom12 naturalStep) (bi1i natCAt))))
		(theorem F omegaIndSet ((O set)) #"zOmega O -> zInd O"
			'(iand (!! iald z @ syl5 naturalZero (bi2d (!! eal z)))
				(!! iald a @ !! iald b @ exp @ exp @ mpbird (Lsyl (!! eal b) anll) @ Lmpd
					(sylc (bi1d (!! eal a)) anll anlr) (Lsyl naturalStep anr))))
		(theorem F pub finiteIffNatural ((bound n set)) #"finiteNat n <-> zNat n"
			'(ibii (Lsyl (bi1i natCAt) (finiteInduction natCInd))
				(!! eex O (syl6 (bi1i finiteCAt) @ Lsyl (mpi finiteCInd omegaInduction) omegaIndSet)
					omegaExists)))
		(theorem F pub omegaFinite ((O set) (bound n set)) #"zOmega O -> (n es. O <-> finiteNat n)"
			'(syl6bbr finiteIffNatural eal))))
