# Transpiled from R0.2b/infinity/separation.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b infinity separation)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b infinity stages) F) R0.2b/infinity/stages:))
	(export F)
	(begin
		(define F (unit "R0.2b/infinity/separation.mm1"))
		(import-unit F R0.2b/infinity/stages:F)
		(def F iAhead ((X u v set) (dummy s set)) wff #"E. s (iPeel X u s /\ iSubset s v)")
		(def F iSep ((X set) (dummy u v set)) class #"relationClass u v (iAhead X u v)")
		(theorem F subsetR ((v w X set)) #"v =s w -> (iSubset X v <-> iSubset X w)"
			(fresh '(!! aleqd a @ imeq2d memREq)))
		(theorem F aheadEdge ((X u v set)) #"iterEdge u v (iSep X) <-> iAhead X u v"
			(fresh '(!! relationAt a b @ exp @ !! exeqd s @ aneqd (Lsyl peelL anl) (Lsyl subsetR anr))))
		(theorem F aheadMake ((X a b c set) (bound s set))
			#"iSubset a b -> iPeel X b c -> iPeel X a s -> iAhead X a c"
			(fresh '(exp @ exp @ Lsyl (!! iex s) @ iand anr @ Lmpd anll @ Lmpd anlr (Lsyl peelMonotone anr))))
		(theorem F aheadSub ((X a b c set)) #"iSubset a b -> iPeel X b c -> iAhead X a c"
			(fresh '(!! eex s (Lcom12 @ com23 aheadMake) (!! peelExists s))))
		(theorem F pub aheadRoot ((X z set) (bound a b set))
			#"zEmpty z -> iterEdge a b (iEdge X) -> iterEdge z b (iSep X)"
			'(syl5 (bi1i peelEdge) @ syl6 (bi2i aheadEdge) (Lsyl aheadSub emptySub)))
		(theorem F aheadUnpack ((X a b c set) (bound s set))
			#"iPeel X a b -> (iPeel X a s /\ iSubset s c) -> iSubset b c"
			'(exp @ mpbid (Lsyl subsetL (sylc peelUnique anrl anl)) anrr))
		(theorem F aheadBound ((X a b c set)) #"iAhead X a c -> iPeel X a b -> iSubset b c"
			(fresh '(!! eex s @ Lcom12 aheadUnpack)))
		(theorem F pub aheadSync ((X set) (bound a b c d set))
			#"iterEdge a c (iSep X) -> iterEdge a b (iEdge X) -> iterEdge c d (iEdge X) -> iterEdge b d (iSep X)"
			'(exp @ syl5 (bi1i peelEdge) @ syl6 (bi2i aheadEdge) @ Lsyl aheadSub @ sylc aheadBound
				(Lsyl (bi1i aheadEdge) anl) (Lsyl (bi1i peelEdge) anr)))
		(theorem F gapSubFalse ((v u set)) #"iGap v u -> ~iSubset v u"
			(fresh '(!! eex a @ mtd anr @ Lcom12 @ syl5 anl (!! inclAt a))))
		(theorem F gapNoAhead ((X u set)) #"iGap X u -> ~iAhead X u u"
			(fresh '(!! nexd s @ sylibr notan2 @ exp @ Lsyl gapSubFalse (sylc peelNew anr anl))))
		(def F local gapRel ((X set) (dummy n v set)) class #"relationClass n v (iGap X v)")
		(theorem F gapEdge ((X n v set)) #"iterEdge n v (gapRel X) <-> iGap X v"
			(fresh '(!! relationAt a b @ La1i @ !! exeqd i @ aneq2d @ noteqd memREq)))
		(theorem F gapStable ((X z set)) #"iSerial X -> iGap X z -> foldStable z (iEdge X) (gapRel X)"
			(fresh
				'(exp @ iand (!! iald e @ a1d @ Lsyl (bi2i gapEdge) anr)
					(!! iald n @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ Lsyl (bi2i gapEdge) @
						Lmpd (Lsyl (bi1i gapEdge) anllr) @ Lmpd (Lsyl (bi1i peelEdge) anr) (Lsyl peelGap an4l)))))
		(theorem F pub stageGap ((X z n v set)) #"iSerial X -> iGap X z -> iStage X z n v -> iGap X v"
			'(exp @ syl6 (bi1i gapEdge) (Lsyl foldInduction (imp gapStable))))
		(theorem F pub stageNoLoop ((X z n v set))
			#"iSerial X -> iGap X z -> iStage X z n v -> ~ iterEdge v v (iSep X)"
			'(exp @ syl6 (con3 (bi1i aheadEdge)) @ syl6 gapNoAhead (imp stageGap)))))
