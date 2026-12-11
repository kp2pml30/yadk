# Transpiled once from R2.3.3/yair/frame.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair frame)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair store) F) R2.3.3/yair/store:)
		(prefix (only (R2.3.3 yair tableRules) F) R2.3.3/yair/tableRules:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/frame"))
		(import-unit F R2.3.3/yair/store:F)
		(import-unit F R2.3.3/yair/tableRules:F)
		(theorem F framePairNe ((j x t h v p set)) #"zOp j x t /\ zOp h v p -> ~ j =s h -> ~ t =s p"
			'(con3d @ exp @ Lsyl anl @ sylc opInject (mpbid (Lsyl opCongP anr) anll) anlr))
		(theorem F frameNoKey ((bound u set) (j x t h set)) #"zOp j x t -> ~ j =s h -> ~ E. u zOp h u t"
			'(con3d @ Lcom12 @ !! eex u @ Lcom12 @ syl6 anl opInject))
		(theorem F framePair ((g h v f p d j x t set))
			#"graph_cut g h f /\ zOp h v p /\ zInsert f p d /\ ~ j =s h /\ zOp j x t -> (t es. d <-> t es. g)"
			(fresh
				'(bitrd (Lsyl insertAt anllr) @ bitrd (Lsyl bior2 @ sylc framePairNe (iand anr an3lr) anlr) @
					bitrd (Lsyl graph_cutAt an4l) (Lsyl bian2 @ sylc frameNoKey anr anlr))))
		(theorem F frameByte ((g h v d j x set))
			#"graph_put g h v d -> ~ j =s h -> (yByte d j x <-> yByte g j x)"
			(fresh '(!! eex f @ !! eex p @ exp @ !! rexeqda t framePair)))
		(theorem F pub graph_putFrame ((g h v d j x set))
			#"graph_put g h v d -> ~ j =s h -> (state_at d j x <-> state_at g j x)"
			(fresh '(exp @ aneqd (imp frameByte) @ !! aleqd u @ imeq1d (imp frameByte))))
		(theorem F frameMemBank ((g t s j x set)) #"zOp g t s -> (state_mem s j x <-> state_at g j x)"
			(fresh
				'(ibid
					(Lcom12 @ !! eex a @ !! eex b @ exp @ mpbid
						(Lsyl state_atCongG @ Lsyl anl @ sylc opInject anll anr) anlr) state_memFrom)))
		(theorem F frameTabBank ((g t s j x set)) #"zOp g t s -> (state_table s j x <-> state_at t j x)"
			(fresh
				'(ibid
					(Lcom12 @ !! eex a @ !! eex b @ exp @ mpbid
						(Lsyl state_atCongG @ Lsyl anr @ sylc opInject anll anr) anlr) table_bankFrom)))
		(theorem F pub store_tableFrame ((V N W class) (s h a k v d j x set))
			#"store_update V N W s h a k v d -> (state_table d j x <-> state_table s j x)"
			(fresh
				'(!! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex g2 @ bitr4d (Lsyl frameTabBank anr)
					(Lsyl frameTabBank an4l))))
		(theorem F pub store_memoryFrame ((V N W class) (s h a k v d j x set))
			#"store_update V N W s h a k v d -> ~ j =s h -> (state_mem d j x <-> state_mem s j x)"
			(fresh
				'(!! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex g2 @ exp @ bitrd
					(Lsyl frameMemBank anlr) @ bitr4d (sylc graph_putFrame anllr anr)
					(Lsyl frameMemBank (Lsyl an4l anl)))))
		(theorem F frameAtUnique ((g h x y set)) #"state_at g h x -> state_at g h y -> x =s y"
			(fresh
				'(exp @ Lmpd (Lsyl anl anl) @ Lsyl (!! get u @ bi1d @ imeqd byteCongB eqeq1) (Lsyl anr anr))))
		(theorem F pub state_memAlias ((d h j x y set))
			#"h =s j -> state_mem d h x -> state_mem d j y -> x =s y"
			(fresh
				'(Lcom12 @ !! eex g @ !! eex t @ exp @ exp @ sylc frameAtUnique (Lsyl anr anll)
					(mpbird (Lsyl state_atCongH anlr) (mpbid (Lsyl frameMemBank (Lsyl anl anll)) anr)))))
		# Both names observe the same patched memory, not separate copies attached to the handles
		(theorem F pub store_alias ((bound m n set) (V N W class) (s h a k v d j set))
			#"store_update V N W s h a k v d -> h =s j -> E. m E. n (state_mem s h m /\ store_content V N W m a k v n /\ state_mem d h n /\ state_mem d j n)"
			(fresh
				'(!! eex g @ !! eex t @ Lcom12 @ !! eximd m @ !! eximd n @ Lcom12 @ !! eex g2 @ exp @ iand
					(iand (iand (sylc state_memFrom (Lsyl an4l anl) (Lsyl an3lr anl)) (Lsyl anllr anl))
						(sylc state_memFrom anlr (Lsyl graph_putAt anllr)))
					(mpbid (Lsyl state_memCongH anr) (sylc state_memFrom anlr (Lsyl graph_putAt anllr))))))
		(theorem F pub table_memoryFrame ((s h i v d j x set))
			#"table_update s h i v d -> (state_mem d j x <-> state_mem s j x)"
			(fresh
				'(!! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ bitr4d (Lsyl frameMemBank anr)
					(Lsyl frameMemBank an4l))))
		(theorem F pub table_tableFrame ((s h i v d j x set))
			#"table_update s h i v d -> ~ j =s h -> (state_table d j x <-> state_table s j x)"
			(fresh
				'(!! eex g @ !! eex t @ !! eex m @ !! eex m2 @ !! eex t2 @ exp @ bitrd
					(Lsyl frameTabBank anlr) @ bitr4d (sylc graph_putFrame anllr anr)
					(Lsyl frameTabBank (Lsyl an4l anl)))))))
