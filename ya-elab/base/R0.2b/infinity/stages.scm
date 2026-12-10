# Transpiled from R0.2b/infinity/stages.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b infinity stages)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b infinity peel) F) R0.2b/infinity/peel:)
		(prefix (only (base R0.2b library equations) F) R0.2b/library/equations:))
	(export F)
	(begin
		(define F (unit "R0.2b/infinity/stages.mm1"))
		(import-unit F R0.2b/infinity/peel:F)
		(import-unit F R0.2b/library/equations:F)
		(def F iEdge ((X set) (dummy a b set)) class #"relationClass a b (iPeel X a b)")
		(theorem F peelL ((u w X v set)) #"u =s w -> (iPeel X u v <-> iPeel X w v)"
			(fresh '(!! aleqd a @ bieq2d @ aneq2d @ !! aleqd i @ imeq2d @ imeq2d memREq)))
		(theorem F peelR ((v w X u set)) #"v =s w -> (iPeel X u v <-> iPeel X u w)"
			(fresh '(!! aleqd a @ bieq1d memREq)))
		(theorem F pub peelEdge ((X u v set)) #"iterEdge u v (iEdge X) <-> iPeel X u v"
			(fresh '(!! relationAt a b @ exp @ bitrd (Lsyl peelL anl) (Lsyl peelR anr))))
		(theorem F peelTotal ((X set)) #"totalEdge (iEdge X)"
			(fresh '(!! ax_gen u @ !! eximi v (bi2i peelEdge) (!! peelExists v))))
		(def F iStage ((X z n v set)) wff #"foldVal z (iEdge X) n v")
		(theorem F pub stageTotal ((X z set) (bound n v set)) #"finiteNat n -> E. v iStage X z n v"
			'(foldTotal peelTotal))
		(theorem F peelSub ((X u v set)) #"iPeel X u v -> iSubset v X"
			(fresh '(!! iald a @ syl6 anl (bi1d peelAt))))
		(theorem F emptySub ((z X set)) #"zEmpty z -> iSubset z X"
			(fresh '(!! iald a @ Lsyl absurd emptyNo)))
		(theorem F subsetL ((v w X set)) #"v =s w -> (iSubset v X <-> iSubset w X)"
			(fresh '(!! aleqd a @ imeq1d memREq)))
		(theorem F stageSub ((X z set) (bound n v set)) #"zEmpty z -> iStage X z n v -> iSubset v X"
			(fresh
				'(syl5 (bi1i foldUnfold) @ eord (exp @ mpbird (Lsyl subsetL anrr) (Lsyl emptySub anl))
					(La1i @ !! eex a @ !! eex b @ Lsyl peelSub (Lsyl (bi1i peelEdge) anr)))))
		(def F iPowerBound ((X P set) (dummy v set)) wff #"A. v (iSubset v X -> v es. P)")
		(theorem F pub powerBound ((X set) (bound P set)) #"E. P iPowerBound X P"
			(fresh 'ax_pow))
		(theorem F stageCoversAt ((X z P set) (bound n v set))
			#"iPowerBound X P -> zEmpty z -> iStage X z n v -> (v es. P /\ iStage X z n v)"
			(fresh '(exp @ exp @ iand (Lmpd (sylc stageSub anlr anr) (Lsyl (!! eal v) anll)) anr)))
		(theorem F pub stageCovers ((X z P set) (bound n v set))
			#"iPowerBound X P -> zEmpty z -> A. n (finiteNat n -> E. v (v es. P /\ iStage X z n v))"
			(fresh '(exp @ !! iald n @ syl5 (!! stageTotal n v) @ !! eximd v @ imp stageCoversAt)))
		(def F iStageInverse ((X z set) (dummy m n v set)) wff
			#"A. v A. m A. n (iStage X z m v -> iStage X z n v -> n =s m)")
		(theorem F invAt ((X z set) (bound v m n set))
			#"iStageInverse X z -> iStage X z m v -> iStage X z n v -> n =s m"
			(fresh '(Lsyl (!! eal n) @ Lsyl (!! eal m) (!! eal v))))
		(theorem F invSome ((X z set) (bound v m n t set))
			#"iStageInverse X z -> iStage X z m v -> E. t A. n (iStage X z n v -> n =s t)"
			(fresh
				'(exp @ !! put t @ exp @ !! iald n @ exp @ eqtr4d
					(Lmpd anr @ Lmpd (anrd anlr) @ Lsyl invAt (anld anlr)) anll)))
		(theorem F invNone ((X z set) (bound v m n t set))
			#"~(E. m iStage X z m v) -> E. t A. n (iStage X z n v -> n =s t)"
			(fresh '(Lsyl (!! iex t) @ !! iald n @ Lsyl absurd @ con3 @ !! put m @ bi2d foldL)))
		(theorem F invFunc ((X z set) (bound v t n set))
			#"iStageInverse X z -> A. v E. t A. n (iStage X z n v -> n =s t)"
			(fresh '(!! iald v @ casesd (Lcom12 @ !! eex m @ Lcom12 invSome) (La1i (!! invNone v m n t)))))
		(theorem F pub omegaFromStageInverse ((X z set) (bound O set))
			#"zEmpty z -> iStageInverse X z -> E. O zOmega O"
			(fresh
				'(!! eex P
					(exp @ exp @ Lmpd (sylc stageCovers anll anlr) @ Lsyl
						(! omegaFromCodes P v n t O (iStage X z n v)) @ Lsyl invFunc anr) (!! powerBound P))))))
