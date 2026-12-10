# Transpiled from R0.2b/library/function.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library function)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library equations) F) R0.2b/library/equations:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/function.mm1"))
		(import-unit F R0.2b/library/equations:F)
		(def F rightUnique ((R class) (dummy u v x set)) wff
			#"A. x A. u A. v (iterEdge x u R -> iterEdge x v R -> u =s v)")
		(def F local oneRow ((z set) (R class) (n set) (dummy u v set)) wff
			#"A. u A. v (foldVal z R n u -> foldVal z R n v -> u =s v)")
		(theorem F rowOneAt ((z set) (R class) (n set) (bound u v set))
			#"oneRow z R n -> foldVal z R n u -> foldVal z R n v -> u =s v"
			(fresh '(Lsyl (!! eal v) (!! eal u))))
		(theorem F funAt ((R class) (bound x u v set))
			#"rightUnique R -> iterEdge x u R -> iterEdge x v R -> u =s v"
			(fresh '(Lsyl (!! eal v) @ Lsyl (!! eal u) (!! eal x))))
		(theorem F zeroOne ((z set) (R class) (bound n set)) #"zEmpty n -> oneRow z R n"
			(fresh
				'(!! iald u @ !! iald v @ exp @ exp @ eqtr4d (mpbid (Lsyl foldZeroEq anll) anlr)
					(mpbid (Lsyl foldZeroEq anll) anr))))
		(theorem F cross ((z set) (R class) (bound n a b u v set))
			#"(rightUnique R /\ oneRow z R n) -> (foldVal z R n a /\ iterEdge a u R) -> (foldVal z R n b /\ iterEdge b v R) -> u =s v"
			(fresh
				'(exp @ exp @ Lmpd
					(mpbird (Lsyl edgeL (Lmpd anrl (Lmpd (anwl anrl) (Lsyl rowOneAt anllr)))) anrr)
					(Lmpd (anwl anrr) (Lsyl funAt an3l)))))
		(theorem F mergeEx ((G r wff) (bound a b set) (p (wff a)) (q (wff b)) (h #"G -> p -> q -> r"))
			#"G -> E. a p -> E. b q -> r"
			'(Lcom12 @ !! eex a @ Lcom12 @ exp @ Lcom12 @ !! eex b @ Lcom12 @ imp h))
		(theorem F succOne ((z set) (R class) (bound n m set))
			#"(rightUnique R /\ oneRow z R n) -> zSucc n m -> oneRow z R m"
			(fresh
				'(exp @ !! iald u @ !! iald v @ exp @ exp @ Lmpd
					(mpbid (Lsyl (!! foldSuccEq n m v b) anllr) anr) @ Lmpd
					(mpbid (Lsyl (!! foldSuccEq n m u a) anllr) anlr) (Lsyl (!! mergeEx a b cross) an3l))))
		(def F local uniqueDom ((z set) (R class) (dummy n set)) class #"{n | oneRow z R n}")
		(theorem F uniqueAt ((z set) (R class) (n set)) #"n ec. uniqueDom z R <-> oneRow z R n"
			(fresh '(!! foldBeta x @ !! aleqd u @ !! aleqd v @ imeqd foldL (imeq1d foldL))))
		(theorem F uniqueInd ((z set) (R class)) #"rightUnique R -> zIndC (uniqueDom z R)"
			(fresh
				'(iand (La1i @ !! ax_gen e @ Lsyl (bi2i uniqueAt) zeroOne)
					(!! iald n @ !! iald m @ exp @ Lsyl (imim2i (bi2i uniqueAt)) @ Lsyl succOne
						(iand anl (Lsyl (bi1i uniqueAt) anr))))))
		(theorem F pub foldFunction ((z set) (R class) (bound n u v set))
			#"rightUnique R -> finiteNat n -> foldVal z R n u -> foldVal z R n v -> u =s v"
			(fresh '(syl6 rowOneAt @ syl6 (bi1i uniqueAt) @ Lsyl finiteInduction uniqueInd)))))
