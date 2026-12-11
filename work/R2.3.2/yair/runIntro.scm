# Transpiled once from R2.3.2/yair/runIntro.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair runIntro)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair bridge) F) R2.3.2/yair/bridge:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/runIntro"))
		(import-unit F R2.3.2/yair/bridge:F)
		(def F readCopies ((bound v e o set) (P (wff v e o)) (a b q set)) wff
			#"A. o (o =s q -> A. v (v =s a -> A. e (e =s b -> P)))")
		(theorem F copyAt ((bound v e o set) (P (wff v e o)) (a b q set))
			#"o =s q /\ v =s a /\ e =s b /\ P -> readCopies v e o P a b q"
			'(sylc ax_12 (anwll anl) @ sylc ax_12 anllr @ sylc ax_12 anlr anr))
		(theorem F readLift ((bound e set) (G wff) (P (wff e))) #"(G -> A. e P) -> A. e (G -> P)"
			'(cases (exp @ Lsyl (alimi ax_1) (Lmpd anl anr)) (a1d @ iald absurd)))
		(theorem F decodeEntry ((bound v e set) (P (wff v e)) (a b d set))
			#"zOp a b d -> A. v (v =s a -> A. e (e =s b -> P)) -> A. v A. e (zOp v e d -> P)"
			'(!! alimd v @ syl5 readLift @ !! alimd e @ exp @ exp @ Lmpd (Lsyl anr @ sylc opInject anr anll) @
				Lmpd (Lsyl anl @ sylc opInject anr anll) anlr))
		(theorem F decodeCopies ((bound v e o set) (P (wff v e o)) (a b q c t set))
			#"zOp a b c /\ zOp c q t /\ readCopies v e o P a b q -> t ec. yProg v e o P"
			(fresh
				'(sylibr progMem @ !! iald d @ imp @ !! alimd o @ exp @ exp @ sylc decodeEntry
					(mpbird (Lsyl opCongP @ Lsyl anl @ sylc opInject anr anllr) an3l)
					(Lmpd (Lsyl anr @ sylc opInject anr anllr) anlr))))
		(theorem F runCopies ((bound v e o set) (P (wff v e o)) (a b q c set))
			#"zOp a b c /\ readCopies v e o P a b q -> yRun (yProg v e o P) c q"
			(fresh
				'(mpi (!! orderedPairExists t) @ !! eximd t @ exp @ iand anr
					(Lsyl decodeCopies @ iand (iand anll anr) anlr))))
		(theorem F pub yRunIntro ((bound v e o set) (P (wff v e o)) (c set))
			#"zOp v e c -> P -> yRun (yProg v e o P) c o"
			(fresh
				'(exp @ mpi (!! ax_6 a) @ Lcom12 @ !! eex a @ Lcom12 @ exp @ mpi (!! ax_6 b) @ Lcom12 @ !! eex
					b @ Lcom12 @ exp @ mpi (!! ax_6 q) @ Lcom12 @ !! eex q @ Lcom12 @ exp @ mpbid
					(Lsyl runCongO anr) @ Lsyl runCopies @ iand
					(mpbird (Lsyl opCongB anlr) @ mpbird (Lsyl opCongA anllr) an4l)
					(Lsyl copyAt @ iand (iand (iand (eqcomd anr) (eqcomd anllr)) (eqcomd anlr)) an3lr))))))
