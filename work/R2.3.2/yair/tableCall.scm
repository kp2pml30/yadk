# Transpiled once from R2.3.2/yair/tableCall.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair tableCall)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair tableRules) F) R2.3.2/yair/tableRules:)
		(prefix (only (R2.3.2 yair sum) F) R2.3.2/yair/sum:)
		(prefix (only (R2.3.2 yair progress) F) R2.3.2/yair/progress:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/tableCall"))
		(import-unit F R2.3.2/yair/tableRules:F)
		(import-unit F R2.3.2/yair/sum:F)
		(import-unit F R2.3.2/yair/progress:F)
		# Read a code handle from the table, then jump to that value with one word and the unchanged world
		(def F table_call ((V T class) (o s h i acc set) (dummy ret set)) wff
			#"table_get V c64 T o s h i ret (sumArm1 o ret acc s)")
		(theorem F pub table_callTotal ((bound o set) (V T class) (s h i acc set))
			#"E. o table_call V T o s h i acc"
			'(!! progress_res _ aux3 @ progress_mk0 @ ! progress_mk _ aux2 _ aux1 _ @ !! progress_mk _ aux4 progress_jump))
		(theorem F table_cellCongX ((s h i x u set)) #"x =s u -> (table_cell s h i x <-> table_cell s h i u)"
			'(!! exeqd t @ aneq2d state_atCongM))
		(theorem F table_callPresent ((bound x set) (s h i ret set))
			#"table_cell s h i ret -> E. x (table_cell s h i x /\ x ec. yAt1 ret)"
			'(!! put x @ exp @ iand (mpbird (Lsyl table_cellCongX anl) anr) (Lsyl (bi2i at1Mem) anl)))
		# The concrete return block is the member of this table's code signature in the linked example
		(theorem F pub table_callSafe
			((V Ct class) (heap asum aret h i set) (bound s acc o set) (hl #"sumLaws V")
				(hne #"~ asum =s aret"))
			#"wW V c64 i /\ wW V c64 acc /\ table_cell s h i aret -> table_call V (yAt1 aret) o s h i acc -> yGood (sumPc V heap asum aret) (sumD asum aret) Ct o"
			'(!! wpRes aux1 anll (Lsyl table_callPresent anr) @ exp @ Lsyl arm1Good @ iand
				(mpbird (Lsyl codeCong @ Lsyl (bi1i at1Mem) anrr) (La1i (sumRetCode hl hne)))
				(Lsyl anlr anl)))
		(theorem F pub table_callInhabited ((bound s set) (h i ret set)) #"E. s table_cell s h i ret"
			'(!! eex t
				(mpi (!! table_graphExists b) @ Lcom12 @ !! eex b @ Lcom12 @ exp @ mpi
					(! orderedPairExists aux1 _ s) @ !! eximd s @ exp @ Lsyl (!! table_cellIntro t) @ iand
					(sylc table_bankFrom anr anlr) anll) (!! table_graphExists t)))
		(theorem F pub table_callJumps ((bound o c set) (V class) (s h i acc ret set))
			#"wW V c64 i /\ table_cell s h i ret -> E. o (table_call V (yAt1 ret) o s h i acc /\ E. c yJc o c)"
			'(mpi table_callTotal @ !! eximd o @ exp @ iand anr @ Lmpd anr @ Lsyl
				(!! wpRes aux1 anl (Lsyl table_callPresent anr) @ a1d @ !! wpMk0 aux2 @ a1d @ !! wpMk aux4 @ a1d @ !! wpMk aux3 @ La1i @
					La1i @ !! eximi c anr) anl))))
