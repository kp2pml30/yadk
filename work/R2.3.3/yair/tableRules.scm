# Transpiled once from R2.3.3/yair/tableRules.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair tableRules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair table) F) R2.3.3/yair/table:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/tableRules"))
		(import-unit F R2.3.3/yair/table:F)
		(theorem F table_bankFrom ((g t s h m set)) #"zOp g t s -> state_at t h m -> state_table s h m"
			(fresh
				'(exp @ !! put a @ exp @ !! put b @ exp @ iand
					(mpbird (Lsyl opCongB anl) (mpbird (Lsyl opCongA anrl) (Lsyl anl anrr)))
					(mpbird (Lsyl state_atCongG anl) (Lsyl anr anrr)))))
		(theorem F table_graphExists ((bound g set) (h v set)) #"E. g state_at g h v"
			(fresh '(eximi graph_putAt graph_putExists)))
		(theorem F table_cellIntro ((bound t set) (s h i ret set))
			#"state_table s h t /\ state_at t i ret -> table_cell s h i ret"
			'(!! iex t))
		(theorem F table_updateIntro ((bound g t m m2 t2 set) (s h i x d set))
			#"zOp g t s /\ state_at t h m /\ graph_put m i x m2 /\ graph_put t h m2 t2 /\ zOp g t2 d -> table_update s h i x d"
			'(Lsyl (!! iex g) @ Lsyl (!! iex t) @ Lsyl (!! iex m) @ Lsyl (!! iex m2) (!! iex t2)))
		(theorem F pub table_updateExists ((bound m d set) (s h i x set))
			#"state_table s h m -> E. d table_update s h i x d"
			(fresh
				'(!! eex g @ !! eex t @ !! eex m2
					(Lcom12 @ exp @ !! eex t2
						(Lcom12 @ exp @ mpi (!! orderedPairExists d) @ !! eximd d @ exp @ table_updateIntro)
						(!! graph_putExists t2)) (!! graph_putExists m2))))
		(theorem F pub table_readAfterSet ((s h i x d set)) #"table_update s h i x d -> table_cell d h i x"
			(fresh
				'(!! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ Lsyl (!! table_cellIntro m2) @ iand
					(sylc table_bankFrom anr (Lsyl graph_putAt anlr)) (Lsyl graph_putAt anllr))))
		(theorem F pub table_setWp
			((bound u d set) (V N T class) (o s h i x set) (C (wff d)) (F G wff)
				(hg #"F -> wW V N i /\ x ec. T /\ E. u (table_cell s h i u /\ u ec. T)")
				(hc #"F -> table_update s h i x d -> C -> G"))
			#"F -> table_set V N T o s h i x d C -> G"
			(fresh
				'(wpRes hg (Lsyl (!! eex u @ Lsyl (!! eex m @ Lsyl table_updateExists anl) anl) (Lsyl anr hg))
					hc)))))
