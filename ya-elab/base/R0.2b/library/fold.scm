# Transpiled from R0.2b/library/fold.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library fold)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library noconfusion) F) R0.2b/library/noconfusion:)
		(prefix (only (base R0.2b library recursion) F) R0.2b/library/recursion:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/fold.mm1"))
		(import-unit F R0.2b/library/noconfusion:F)
		(import-unit F R0.2b/library/recursion:F)
		# The index and value are actual sets; a graph holds Kuratowski ordered pairs.
		(def F cell ((n v G set) (dummy p set)) wff #"E. p (zOp n v p /\ p es. G)")
		(def F foldClosed ((C I z set) (R class) (dummy e m n v w set)) wff
			#"(A. e (zEmpty e -> cell e z C -> cell e z I)) /\ A. n A. m A. v A. w (cell n v I -> zSucc n m -> iterEdge v w R -> cell m w C -> cell m w I)")
		(def F foldIn ((C z set) (R class) (n v set) (dummy I set)) wff
			#"cell n v C /\ A. I (foldClosed C I z R -> cell n v I)")
		(def F foldVal ((z set) (R class) (n v set) (dummy C set)) wff #"E. C foldIn C z R n v")
		(def F totalEdge ((R class) (dummy v w set)) wff #"A. v E. w iterEdge v w R")
		(theorem F cellWiden ((n v C D set)) #"incl C D -> cell n v C -> cell n v D"
			(fresh '(!! eximd p @ anim2d (!! inclAt p))))
		(theorem F addCell ((bound C D p set) (n v set))
			#"zOp n v p -> (incl C D /\ p es. D) -> (incl C D /\ cell n v D)"
			(fresh '(exp @ iand anrl @ Lsyl (!! iex p) @ iand anl anrr)))
		(theorem F growOp ((bound C D p set) (n v set)) #"zOp n v p -> E. D (incl C D /\ cell n v D)"
			(fresh '(mpi (!! hullExists D) @ !! eximd D @ !! addCell C D p)))
		(theorem F cellHull ((bound C D set) (n v set)) #"E. D (incl C D /\ cell n v D)"
			(fresh '(!! eex p (!! growOp C D p) (! orderedPairExists n v p))))
		(theorem F cellExists ((bound C set) (n v set)) #"E. C cell n v C"
			(fresh '(!! eximi C anr @ !! cellHull D C)))
		(theorem F foldBaseAt ((C I z set) (R class) (bound e set))
			#"foldClosed C I z R -> zEmpty e -> cell e z C -> cell e z I"
			(fresh '(Lsyl (!! eal e) anl)))
		(theorem F foldStepAt ((C I z set) (R class) (bound n m v w set))
			#"foldClosed C I z R -> cell n v I -> zSucc n m -> iterEdge v w R -> cell m w C -> cell m w I"
			(fresh '(Lsyl (!! eal w) @ Lsyl (!! eal v) @ Lsyl (!! eal m) @ Lsyl (!! eal n) anr)))
		(theorem F foldLeast ((C z set) (R class) (bound I set) (n v set))
			#"foldIn C z R n v -> foldClosed C I z R -> cell n v I"
			'(Lsyl eal anr))
		(theorem F foldI ((bound C set) (z set) (R class) (n v set)) #"foldIn C z R n v -> foldVal z R n v"
			'iex)
		(theorem F baseIn ((bound C e set) (z set) (R class)) #"cell e z C -> zEmpty e -> foldIn C z R e z"
			(fresh '(exp @ iand anl @ !! iald I @ exp @ Lmpd anll @ Lmpd anlr (Lsyl foldBaseAt anr))))
		(theorem F pub foldZero ((z set) (R class) (bound e set)) #"zEmpty e -> foldVal z R e z"
			(fresh '(!! eex C (syl6 (!! foldI C) baseIn) (!! cellExists C))))
		(theorem F stepIn ((C z set) (R class) (bound n m v w set))
			#"foldIn C z R n v -> zSucc n m -> iterEdge v w R -> cell m w C -> foldIn C z R m w"
			(fresh
				'(exp @ exp @ exp @ iand anr @ !! iald I @ exp @ Lmpd anlr @ Lmpd anllr @ Lmpd an3lr @ Lmpd
					(Lmpd anr (Lsyl foldLeast an4l)) (Lsyl foldStepAt anr))))
		(theorem F foldClosedDown ((C D I z set) (R class))
			#"incl C D -> foldClosed D I z R -> foldClosed C I z R"
			(fresh
				'(exp @ iand
					(!! iald e @ exp @ exp @ Lmpd (sylc cellWiden an3l anr)
						(Lmpd anlr (Lsyl foldBaseAt anllr)))
					(!! iald n @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ exp @ Lmpd
						(sylc cellWiden an5l anr) @ Lmpd anlr @ Lmpd anllr @ Lmpd an3lr
						(Lsyl foldStepAt an4lr)))))
		(theorem F foldWiden ((bound C D set) (z set) (R class) (n v set))
			#"incl C D -> foldIn C z R n v -> foldIn D z R n v"
			(fresh
				'(exp @ iand (sylc cellWiden anl (Lsyl anl anr)) @ !! iald I @ exp @ Lmpd
					(sylc foldClosedDown anll anr) (Lsyl foldLeast anlr))))
		(theorem F stepHull ((bound C D set) (z set) (R class) (bound n m v w set))
			#"(incl C D /\ cell m w D) -> foldIn C z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			(fresh
				'(exp @ exp @ exp @ Lsyl (!! foldI D) @ Lmpd an3lr @ Lmpd anr @ Lmpd anlr @ Lsyl stepIn
					(sylc foldWiden an4l anllr))))
		(theorem F pub foldSucc ((z set) (R class) (bound n m v w set))
			#"foldVal z R n v -> zSucc n m -> iterEdge v w R -> foldVal z R m w"
			(fresh '(!! eex C @ !! eex D stepHull (!! cellHull C D))))
		(theorem F fUpL ((a b c u set)) #"a =s b -> (upair a c u <-> upair b c u)"
			(fresh '(!! aleqd i @ bieq2d @ oreq1d eqeq2)))
		(theorem F fUpR ((a b c u set)) #"a =s b -> (upair c a u <-> upair c b u)"
			(fresh '(!! aleqd i @ bieq2d @ oreq2d eqeq2)))
		(theorem F fOpL ((a b c u set)) #"a =s b -> (zOp a c u <-> zOp b c u)"
			(fresh '(!! exeqd s @ !! exeqd t @ aneq1d @ aneqd (bitrd fUpL fUpR) fUpL)))
		(theorem F fOpR ((a b c u set)) #"a =s b -> (zOp c a u <-> zOp c b u)"
			(fresh '(!! exeqd s @ !! exeqd t @ aneq1d @ aneq2d fUpR)))
		(theorem F cellL ((a b v G set)) #"a =s b -> (cell a v G <-> cell b v G)"
			(fresh '(!! exeqd p @ aneq1d fOpL)))
		(theorem F cellR ((a b n G set)) #"a =s b -> (cell n a G <-> cell n b G)"
			(fresh '(!! exeqd p @ aneq1d fOpR)))
		(theorem F foldL ((a b z set) (R class) (v set)) #"a =s b -> (foldVal z R a v <-> foldVal z R b v)"
			(fresh '(!! exeqd C @ aneqd cellL (!! aleqd I @ imeq2d cellL))))
		(theorem F foldR ((a b z set) (R class) (n set)) #"a =s b -> (foldVal z R n a <-> foldVal z R n b)"
			(fresh '(!! exeqd C @ aneqd cellR (!! aleqd I @ imeq2d cellR))))
		(def F local hasFold ((z set) (R class) (n set) (dummy v set)) wff #"E. v foldVal z R n v")
		(theorem F domainBase ((z set) (R class) (bound e set)) #"zEmpty e -> hasFold z R e"
			(fresh '(Lsyl (!! put v @ bi2d foldR) foldZero)))
		(theorem F domainAt ((z set) (R class) (bound n m v w set))
			#"foldVal z R n v -> zSucc n m -> iterEdge v w R -> hasFold z R m"
			(fresh '(exp @ exp @ Lsyl (!! iex w) @ Lmpd anr @ Lmpd anlr (Lsyl foldSucc anll))))
		(theorem F domainNext ((z set) (R class) (bound n m v w set))
			#"foldVal z R n v -> zSucc n m -> (E. w iterEdge v w R) -> hasFold z R m"
			(fresh '(exp @ Lcom12 @ !! eex w @ Lcom12 @ imp domainAt)))
		(theorem F domainCase ((z set) (R class) (bound n m v set))
			#"totalEdge R -> zSucc n m -> foldVal z R n v -> hasFold z R m"
			(fresh '(exp @ exp @ Lmpd (Lsyl (!! eal v) anll) @ Lmpd anlr (Lsyl domainNext anr))))
		(theorem F domainStep ((z set) (R class) (bound n m set))
			#"totalEdge R -> zSucc n m -> hasFold z R n -> hasFold z R m"
			(fresh '(exp @ Lcom12 @ !! eex v @ Lcom12 @ imp domainCase)))
		# Capture-safe beta for comprehension, as in the machine bridge.
		(theorem F foldAlEq ((t set) (bound x set) (p (wff x)) (q wff) (h #"x =s t -> (p <-> q)"))
			#"(A. x (x =s t -> p)) <-> q"
			'(ibii (get @ syld Lmpcom (bi1d h)) (iald @ Lcom12 @ bi2d h)))
		(theorem F foldBeta ((t set) (bound x set) (p (wff x)) (q wff) (h #"x =s t -> (p <-> q)"))
			#"t ec. {x | p} <-> q"
			'(bitr ax_clab (bitr (!! foldAlEq y @ !! aleqd x @ imeq1d eqeq2) (foldAlEq h))))
		(def F local foldDom ((z set) (R class) (dummy n set)) class #"{n | hasFold z R n}")
		(theorem F domAt ((z set) (R class) (n set)) #"n ec. foldDom z R <-> hasFold z R n"
			(fresh '(!! foldBeta x @ !! exeqd v foldL)))
		(theorem F domInductive ((z set) (R class)) #"totalEdge R -> zIndC (foldDom z R)"
			(fresh
				'(iand (La1i @ !! ax_gen e @ Lsyl (bi2i domAt) domainBase)
					(!! iald a @ !! iald b @ exp @ exp @ Lsyl (bi2i domAt) @ Lmpd (Lsyl (bi1i domAt) anlr)
						(Lmpd anr (Lsyl domainStep anll))))))
		(theorem F pub foldTotal ((z set) (R class) (bound n v set))
			#"totalEdge R -> finiteNat n -> E. v foldVal z R n v"
			(fresh '(syl6 (bi1i domAt) @ Lsyl finiteInduction domInductive)))))
