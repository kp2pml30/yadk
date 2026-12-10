# Transpiled from R0.2b/infinity/diagonal.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b infinity diagonal)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b infinity separation) F) R0.2b/infinity/separation:)
		(prefix (only (base R0.2b library compare) F) R0.2b/library/compare:))
	(export F)
	(begin
		(define F (unit "R0.2b/infinity/diagonal.mm1"))
		(import-unit F R0.2b/infinity/separation:F)
		(import-unit F R0.2b/library/compare:F)
		(theorem F rootReady ((X z set)) #"zEmpty z -> cmpRoot z (iEdge X) (iSep X)"
			(fresh '(!! iald a @ !! iald b aheadRoot)))
		(theorem F syncReady ((X set)) #"cmpSync (iEdge X) (iSep X)"
			(fresh '(!! ax_gen a @ !! ax_gen b @ !! ax_gen c @ !! ax_gen d aheadSync)))
		(theorem F noDiag ((p q wff)) #"~p -> ((q \/ p) \/ p) -> q"
			'(eord (eord idd absurd) absurd))
		(def F local iComparable ((X z set) (dummy m n v set)) wff
			#"A. v A. m A. n (iStage X z m v -> iStage X z n v -> cmpOut (iSep X) n v m v)")
		(theorem F cmpAt ((X z set) (bound v m n set))
			#"iComparable X z -> iStage X z m v -> iStage X z n v -> cmpOut (iSep X) n v m v"
			(fresh '(Lsyl (!! eal n) @ Lsyl (!! eal m) (!! eal v))))
		(theorem F diagUnique ((X z set) (bound v m n set))
			#"iComparable X z -> iSerial X -> iGap X z -> iStage X z m v -> iStage X z n v -> n =s m"
			'(exp @ exp @ exp @ exp @ Lmpd (Lmpd anr @ Lmpd anlr (Lsyl cmpAt an4l)) @ Lsyl noDiag @ Lmpd anlr
				@ Lmpd anllr (Lsyl stageNoLoop an3lr)))
		(theorem F comparableInv ((X z set)) #"iComparable X z -> iSerial X -> iGap X z -> iStageInverse X z"
			(fresh '(exp @ exp @ !! iald v @ !! iald m @ !! iald n @ imp @ imp diagUnique)))
		(theorem F startGap ((X z set)) #"zEmpty z -> z es. X -> iGap X z"
			(fresh '(exp @ !! put a @ exp @ iand (sylc memberFlip anl anrr) (Lsyl emptyNo anrl))))
		(theorem F serialOmega ((X z set) (bound O set))
			#"iComparable X z -> zEmpty z -> (z es. X /\ iSerial X) -> E. O zOmega O"
			(fresh
				'(exp @ exp @ Lmpd (Lmpd (sylc startGap anlr anrl) @ Lmpd anrr (Lsyl comparableInv anll))
					(Lsyl (!! omegaFromStageInverse O) anlr))))
		(theorem F cmpOutEq ((S class) (n m u v set)) #"u =s v -> (cmpOut S n u m v <-> cmpOut S n v m v)"
			'(bitrd (oreq1d @ oreq2d edgeL) (oreq2d edgeR)))
		(theorem F sameCompare ((X z set) (bound m n u v set))
			#"u =s v -> zEmpty z -> iStage X z m v -> iStage X z n v -> cmpOut (iSep X) n v m v"
			'(exp @ exp @ exp @ mpbid (Lsyl cmpOutEq an3l) @ Lmpd anlr @ Lmpd (mpbird (Lsyl foldR an3l) anr) @
				Lsyl (mpi syncReady foldCompare) (Lsyl rootReady anllr)))
		(theorem F diagComparable ((X z set)) #"zEmpty z -> iComparable X z"
			(fresh '(!! iald v @ !! iald m @ !! iald n @ !! eex u sameCompare (! ax_6 u v))))
		(theorem F emptyOmega ((bound z O set)) #"zEmpty z -> E. O zOmega O"
			(fresh
				'(!! eex X (Lcom12 @ exp @ Lmpd anr @ Lmpd anl (Lsyl serialOmega (Lsyl diagComparable anl)))
					(!! serialExists X))))
		(theorem F pub omegaExists ((bound O set)) #"E. O zOmega O"
			(fresh '(!! eex z emptyOmega (!! emptySet z))))))
