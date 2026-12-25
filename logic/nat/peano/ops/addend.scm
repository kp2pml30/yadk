# The second summand of a nonzero sum is a natural: a fold has only finitely many steps
(define-library (logic nat peano ops addend)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat peano ops summand) F) logic/nat/peano/ops/summand:))
	(export F)
	(begin
		(define F (unit "logic/nat/peano/ops/addend"))
		(import-unit F logic/nat/peano/ops/summand:F)
		(def F local finIndex ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F finIndexAt ((a b set)) #"iterEdge a b finIndex <-> finiteNat a"
			'(!! relationAt x y (exp (Lsyl opsFiniteEq anl))))
		(theorem F finIndexStable ((R class) (z set)) #"T. -> foldStable z R finIndex"
			'(iand (!! iald e @ exp @ Lsyl (bi2i finIndexAt) (Lsyl finiteZero anr))
				(!! iald n @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ Lsyl (bi2i finIndexAt)
					(sylc finiteStep (Lsyl (bi1i finIndexAt) anllr) anlr))))
		(theorem F finIndexOf ((R class) (z n r set)) #"foldVal z R n r -> finiteNat n"
			'(Lsyl (bi1i finIndexAt) (ax_mp (ax_mp tru finIndexStable) foldInduction)))
		(theorem F pub finiteAddend ((a b c set)) #"zPlus a b c -> finiteNat b" 'finIndexOf)
		(theorem F pub pAddNatR ((A B class)) #"~ pAdd A B = mz -> pNat B"
			(let ((h '(Lsyl anl anr)))
				`(Lmpd (!! someBit i) @ !! opsElim i @ exp @ Lmpd (Lsyl (bi1i opsBit) anr) @
					!! opsElim a @ !! opsElim b @ !! opsElim c @ exp @
					!! opsNatI b (Lsyl finiteAddend (Lsyl anr ,h)) (Lsyl anr (Lsyl anl ,h)))))))
