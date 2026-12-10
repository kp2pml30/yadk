# Transpiled from R0.2b/library/equations.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library equations)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library invariant) F) R0.2b/library/invariant:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/equations.mm1"))
		(import-unit F R0.2b/library/invariant:F)
		(def F foldGen ((z set) (R class) (n v set) (dummy a b set)) wff
			#"(zEmpty n /\ v =s z) \/ E. a E. b (foldVal z R a b /\ zSucc a n /\ iterEdge b v R)")
		(def F local genClass ((z set) (R class) (dummy a b set)) class
			#"relationClass a b (foldGen z R a b)")
		(theorem F memREq ((a b i set)) #"a =s b -> (i es. a <-> i es. b)"
			'(ibid ax_9 (Lsyl ax_9 eqcom)))
		(theorem F emptyEq ((a b set)) #"a =s b -> (zEmpty a <-> zEmpty b)"
			(fresh '(!! aleqd i @ noteqd memREq)))
		(theorem F succEqR ((a b i set)) #"a =s b -> (zSucc i a <-> zSucc i b)"
			(fresh '(!! aleqd j @ bieq1d memREq)))
		(theorem F genL ((n m z v set) (R class)) #"n =s m -> (foldGen z R n v <-> foldGen z R m v)"
			(fresh
				'(bitrd (oreq1d @ aneq1d emptyEq) @ oreq2d @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq2d succEqR)))
		(theorem F genR ((u v z n set) (R class)) #"u =s v -> (foldGen z R n u <-> foldGen z R n v)"
			(fresh '(bitrd (oreq1d @ aneq2d eqeq1) @ oreq2d @ !! exeqd a @ !! exeqd b @ aneq2d edgeR)))
		(theorem F genAt ((n v z set) (R class)) #"iterEdge n v (genClass z R) <-> foldGen z R n v"
			(fresh '(!! relationAt a b @ exp @ bitrd (Lsyl genL anl) (Lsyl genR anr))))
		(theorem F linkBase ((z set) (R class) (bound n v set)) #"(zEmpty n /\ v =s z) -> foldVal z R n v"
			'(mpbird (Lsyl foldR anr) (Lsyl foldZero anl)))
		(theorem F linkStep ((z set) (R class) (bound n v a b set))
			#"(foldVal z R a b /\ zSucc a n /\ iterEdge b v R) -> foldVal z R n v"
			'(Lmpd anr @ Lmpd anlr (Lsyl foldSucc anll)))
		(theorem F genVal ((z set) (R class) (bound n v set)) #"foldGen z R n v -> foldVal z R n v"
			(fresh '(eori linkBase (!! eex a @ !! eex b linkStep))))
		(theorem F genBase ((z set) (R class) (bound e set)) #"zEmpty e -> foldGen z R e z"
			(fresh '(orld @ iand Lid eqidd)))
		(theorem F genStep ((z set) (R class) (bound n m v w set))
			#"foldGen z R n v -> zSucc n m -> iterEdge v w R -> foldGen z R m w"
			(fresh
				'(exp @ exp @ orrd @ Lsyl (!! iex n) @ Lsyl (!! iex v) @ iand (iand (Lsyl genVal anll) anlr)
					anr)))
		(theorem F genStable ((z set) (R class)) #"foldStable z R (genClass z R)"
			(fresh
				'(iani (!! ax_gen e @ Lsyl (bi2i genAt) genBase)
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl (bi2i genAt) @
						Lmpd anr @ Lmpd anlr (Lsyl genStep (Lsyl (bi1i genAt) anll))))))
		(theorem F pub foldUnfold ((z set) (R class) (bound n v set)) #"foldVal z R n v <-> foldGen z R n v"
			'(ibii (Lsyl (bi1i genAt) (foldInduction genStable)) genVal))
		(theorem F pub foldZeroEq ((z set) (R class) (bound e v set))
			#"zEmpty e -> (foldVal z R e v <-> v =s z)"
			(fresh
				'(ibid
					(syl5 (bi1i foldUnfold) @ eord (La1i anr) @ Lcom12 @ !! eex a @ !! eex b @ exp @ sylc
						absurd (Lsyl succNonzero anllr) anr) (exp @ linkBase))))
		(theorem F foldPredI ((n z b w set) (R class) (bound v set))
			#"(foldVal z R n b /\ iterEdge b w R) -> E. v (foldVal z R n v /\ iterEdge v w R)"
			(fresh '(!! put v @ bi2d @ aneqd foldR edgeL)))
		(theorem F predecessor ((z set) (R class) (bound a b n m w v set))
			#"(foldVal z R a b /\ zSucc a m /\ iterEdge b w R) -> zSucc n m -> E. v (foldVal z R n v /\ iterEdge v w R)"
			(fresh
				'(exp @ Lsyl (!! foldPredI v) @ iand (mpbid (Lsyl foldL (sylc succInjective anllr anr)) an3l)
					anlr)))
		(theorem F pub foldSuccEq ((z set) (R class) (bound n m w v set))
			#"zSucc n m -> (foldVal z R m w <-> E. v (foldVal z R n v /\ iterEdge v w R))"
			(fresh
				'(ibid
					(syl5 (bi1i foldUnfold) @ eord (exp @ sylc absurd (Lsyl succNonzero anl) anrl)
						(Lcom12 @ !! eex a @ !! eex b @ !! predecessor a b n m w))
					(Lcom12 @ !! eex v @ imp @ com23 foldSucc))))))
