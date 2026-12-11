# Transpiled once from R2.3.3/yair/graph.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair graph)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair state) F) R2.3.3/yair/state:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/graph"))
		(import-unit F R2.3.3/yair/state:F)
		# Functional override, removing all old pairs at the key before inserting the new entry.
		(def F graph_cut ((g h f set) (dummy t v set)) wff #"A. t (t es. f <-> t es. g /\ ~ E. v zOp h v t)")
		(def F graph_put ((g h v d set) (dummy f p set)) wff
			#"E. f E. p (graph_cut g h f /\ zOp h v p /\ zInsert f p d)")
		(theorem F graph_cutExists ((g h set) (bound f set)) #"E. f graph_cut g h f"
			(fresh 'separate))
		(theorem F graph_putIntro ((bound f p set) (g h v d set))
			#"(graph_cut g h f /\ zOp h v p /\ zInsert f p d) -> graph_put g h v d"
			'(Lsyl (!! iex f) (!! iex p)))
		(theorem F pub graph_putExists ((g h v set) (bound d set)) #"E. d graph_put g h v d"
			(fresh
				'(!! eex f
					(!! eex p
						(Lcom12 @ exp @ mpi (!! insertExists d) @ !! eximd d @ exp @ Lsyl graph_putIntro @
							iand anl anr) (!! orderedPairExists p)) (!! graph_cutExists f))))
		(theorem F graph_cutAt ((bound v set) (g h f t set))
			#"graph_cut g h f -> (t es. f <-> t es. g /\ ~ E. v zOp h v t)"
			(fresh '(!! get j @ bi1d @ bieqd elemEq (aneqd elemEq @ noteqd @ !! exeqd v opCongP))))
		(theorem F graph_cutMiss ((g h f t u set)) #"graph_cut g h f -> zOp h u t -> ~ t es. f"
			(fresh '(con2d @ syl6 (con3 (!! put v @ bi2d opCongB)) @ syl6 anr @ bi1d graph_cutAt)))
		(theorem F graph_putHitAux ((g h u v f p d t set))
			#"(graph_cut g h f /\ zOp h v p /\ zInsert f p d) -> (zOp h u t /\ t es. d) -> u =s v"
			'(exp @ Lsyl anr @ sylc opInject
				(mpbid
					(Lsyl opCongP @ Lmpd (sylc graph_cutMiss (Lsyl anll anl) anrl)
						(Lsyl (eor absurdr ax_1) @ mpbid (Lsyl insertAt anlr) anrr)) anrl) (Lsyl anlr anl)))
		(theorem F pub graph_putAt ((g h v d set)) #"graph_put g h v d -> state_at d h v"
			(fresh
				'(!! eex f @ !! eex p @ iand
					(!! put t @ exp @ iand (mpbird (Lsyl opCongP anl) (Lsyl anlr anr))
						(mpbird (Lsyl insertAt anrr) (orrd anl)))
					(!! iald u @ Lcom12 @ !! eex t @ Lcom12 graph_putHitAux))))))
