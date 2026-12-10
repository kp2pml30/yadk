# Transpiled from R2.5.1/source/block.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 source block)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 source span) F) R2.5.1/source/span:))
	(export F)
	(begin
		(define F (unit "R2.5.1/source/block.mm1"))
		(import-unit F R2.5.1/source/span:F)
		(def F block_graph ((tr set) (bound c o t set) (K (wff c o t))) class
			#"relationClass c o (E. t (t =s tr /\ K))")
		(theorem F block_pin ((tr set) (bound t set) (K (wff t)) (Q G wff) (h #"G -> t =s tr -> (K <-> Q)"))
			#"G -> ((E. t (t =s tr /\ K)) <-> Q)"
			'(ibid (!! opsElim t @ exp @ mpbid (sylc h anl anrl) anrr)
				(exp @ !! put t @ exp @ iand anl (mpbird (sylc h anrl anl) anrr))))
		(theorem F pub block_at
			((c o tr set) (bound a b t set) (K (wff a b t)) (Q wff)
				(h #"a =s c -> b =s o -> t =s tr -> (K <-> Q)"))
			#"yRun (block_graph tr a b t K) c o <-> Q"
			(fresh '(!! relationAt a b @ exp @ !! block_pin t (imp h))))
		(def F block_core ((P class) (tr set) (dummy c o t set)) class
			#"block_graph tr c o t (src_raw P c o t)")
		(theorem F pub block_coreAt ((P class) (c o tr set))
			#"yRun (block_core P tr) c o <-> (zEmpty tr /\ yRun P c o)"
			(fresh
				'(!! block_at a b t @ exp @ exp @ aneqd (Lsyl emptyCong anr)
					(bitrd (Lsyl runCongC anll) (Lsyl runCongO anlr)))))
		(theorem F pub block_coreErase ((P class) (c o set) (bound tr set))
			#"E. tr yRun (block_core P tr) c o <-> yRun P c o"
			'(bitr (!! exeqi tr block_coreAt) (!! src_rawErase tr)))
		(def F block_config ((pc s c set) (dummy e z set)) wff
			#"E. z (zEmpty z /\ E. e (zOp s z e /\ zOp pc e c))")
		(theorem F pub block_configExists ((pc s set) (bound c set)) #"E. c block_config pc s c"
			(fresh '(existsBind (existsBind orderedPairExists orderedPairExists) emptySet)))
		(def F block_code ((pc tr set) (bound s o t set) (K (wff s o t)) (dummy c set)) class
			#"block_graph tr c o t (E. s (block_config pc s c /\ K))")
		(theorem F block_admit ((bound c o set) (P (wff c o))) #"P -> yRun (relationClass c o P) c o"
			(fresh
				'(mpi (!! orderedPairExists p) @ !! eximd p @ exp @ iand anr @ Lsyl
					(bi2i (!! relationBit c o)) @ Lsyl (!! iex c) @ Lsyl (!! iex o) @ iand anr anl)))
		(theorem F pub block_intro ((pc tr set) (bound c s o t set) (K (wff s o t)))
			#"block_config pc s c -> t =s tr -> K -> yRun (block_code pc tr s o t K) c o"
			'(exp @ exp @ Lsyl (!! block_admit c o) @ Lsyl (!! iex t) @ iand anlr
				(Lsyl (!! iex s) (iand anll anr))))
		(theorem F block_cfgCong ((pc s j c set)) #"j =s c -> (block_config pc s j <-> block_config pc s c)"
			(fresh '(!! exeqd z @ aneq2d @ !! exeqd e @ aneq2d opCongP)))
		(theorem F block_pick
			((pc j c q tr set) (bound s o t set) (K (wff s o t)) (Q wff)
				(h #"block_config pc s c -> o =s q -> t =s tr -> K -> Q"))
			#"j =s c -> o =s q -> E. t (t =s tr /\ E. s (block_config pc s j /\ K)) -> Q"
			'(exp @ !! opsElim t @ impd @ exp @ !! opsElim s @ exp @ Lmpd anrr @ Lmpd anlr @ Lmpd anllr @ Lsyl
				h (mpbid (Lsyl block_cfgCong an3l) anrl)))
		(theorem F pub block_elim
			((pc c q tr set) (bound s o t set) (K (wff s o t)) (Q wff)
				(h #"block_config pc s c -> o =s q -> t =s tr -> K -> Q"))
			#"yRun (block_code pc tr s o t K) c q -> Q"
			(fresh
				'(!! eex p @ imp @ syl5bi (!! relationBit j o) @ !! opsElim j @ !! opsElim o @ exp @ Lmpd anrr
					@ Lmpd (anrd @ sylc opInject anrl anl) @ Lsyl (!! block_pick s o t h)
					(anld @ sylc opInject anrl anl))))
		(theorem F pub block_witness ((pc tr set) (bound c s o t set) (K (wff s o t)))
			#"t =s tr -> K -> E. c (block_config pc s c /\ yRun (block_code pc tr s o t K) c o)"
			'(exp @ mpi (!! block_configExists c) @ !! eximd c @ exp @ iand anr
				(Lmpd anlr (Lmpd anll (Lsyl (!! block_intro c s o t) anr)))))))
