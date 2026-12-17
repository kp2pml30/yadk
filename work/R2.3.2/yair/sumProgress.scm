# Transpiled once from R2.3.2/yair/sumProgress.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair sumProgress)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair runIntro) F) R2.3.2/yair/runIntro:)
		(prefix (only (R2.3.2 yair progress) F) R2.3.2/yair/progress:)
		(prefix (only (R2.3.2 yair sum) F) R2.3.2/yair/sum:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/sumProgress"))
		(import-unit F R2.3.2/yair/runIntro:F)
		(import-unit F R2.3.2/yair/progress:F)
		(import-unit F R2.3.2/yair/sum:F)
		(theorem F progress_dec
			((bound x r o set) (e set) (W class) (A (wff x r)) (K (wff x r o)) (h #"A -> E. o K"))
			#"yDecA e W x r A -> E. o yDec e W x r K"
			'(Lsyl excom @ Lsyl (!! eximi x excom) @ Lmpd anl @ Lsyl exim @ Lsyl (!! alimi x exim) @ Lsyl
				(!! alimi x @ !! alimi r @ exp @ Lmpd (Lsyl h @ Lmpd anrr (Lmpd anrl anl))
					(Lsyl (!! eximd o ian) anr)) anr))
		(theorem F progress_nil ((bound o set) (e set) (K (wff o)) (h #"E. o K"))
			#"yNilA e T. -> E. o yNil e K"
			'(Lsyl (existsWith h) anl))
		(theorem F sumCoreProgress ((bound o set) (V class) (heap asum p n acc ret st set))
			#"E. o sumCore V heap asum o p n acc ret st"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18)
				'(progress_res @ progress_res @ progress_branch
					(progress_mk0 @ progress_mk @ progress_mk progress_jump)
					(progress_res @ progress_res @ progress_res @ progress_res @ progress_res @ progress_res @
						progress_mk0 @ progress_mk @ progress_mk @ progress_mk @ progress_mk @ progress_mk
						progress_jump))))
		(theorem F sumBodyProgress ((bound o set) (V R class) (heap asum e set))
			#"sumArgs V R e -> E. o sumBody V R heap asum e o"
			'(!! progress_dec aux6 aux1 _ @ !! progress_dec aux7 aux2 _ @ !! progress_dec aux8 aux3 _ @ !! progress_dec aux9 aux4 _ @ !! progress_dec aux10 aux5 _ @ progress_nil
				sumCoreProgress))
		(theorem F retBodyProgress ((bound o set) (V class) (e set)) #"e ec. qRet V -> E. o retBody V e o"
			'(sylbi (!! qMem aux3 aux4 aux1 aux2) @ progress_dec @ progress_dec @ progress_nil @ !! progress_res _ aux5 progress_exit))
		(theorem F ctrUse ((bound v e set) (C (wff v e)) (c set) (G wff) (h #"zOp v e c -> C -> G"))
			#"c ec. yCtr v e C -> G"
			'(sylbi ctrMem @ Lmpd anl @ Lsyl ex2E @ Lsyl
				(!! alimi v @ !! alimi e @ exp @ Lmpd (Lmpd anr anl) (Lsyl h anr)) anr))
		# A constructor proof of local body progress lifts to an actual run; neither validation nor dispatch supplies a default outcome
		(theorem F pub progress_block
			((bound v e o set) (P (wff v e o)) (T (wff v e)) (Pc class) (c set) (body #"T -> E. o P")
				(run #"zOp v e c -> P -> yRun Pc c o"))
			#"c ec. yCtr v e T -> yLive Pc c"
			'(!! ctrUse v e @ exp @ Lmpd (Lsyl body anr) @ !! eximd o @ exp @ sylc run anll anr))
		(theorem F sumRunOf ((bound v e o set) (V class) (heap asum aret c set))
			#"zOp v e c -> (v =s asum /\ sumBody V (yAt1 aret) heap asum e o \/ v =s aret /\ retBody V e o) -> yRun (sumPc V heap asum aret) c o"
			'(!! yRunIntro v e o))
		(theorem F pub sumEntryProgress ((V class) (heap asum aret c set))
			#"c ec. sumTyped V asum aret -> yLive (sumPc V heap asum aret) c"
			'(sylbi (!! uMem aux1) @ eor
				(!! progress_block v e o
					(Lsyl (!! eximi o orl) @ Lmpd (Lsyl sumBodyProgress anr) (Lsyl (!! eximd o ian) anl))
					sumRunOf)
				(!! progress_block v e o
					(Lsyl (!! eximi o orr) @ Lmpd (Lsyl retBodyProgress anr) (Lsyl (!! eximd o ian) anl))
					sumRunOf)))
		(theorem F pub sumTotal ((V class) (heap asum aret set))
			#"yBodiesTotal (sumPc V heap asum aret) (sumD asum aret) (sumTyped V asum aret)"
			'(!! ax_gen aux1 @ a1d sumEntryProgress))))
