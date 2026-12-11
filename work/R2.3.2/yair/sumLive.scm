# Transpiled once from R2.3.2/yair/sumLive.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair sumLive)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair sumJumps) F) R2.3.2/yair/sumJumps:)
		(prefix (only (R2.3.2 yair sumProgress) F) R2.3.2/yair/sumProgress:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/sumLive"))
		(import-unit F R2.3.2/yair/sumJumps:F)
		(import-unit F R2.3.2/yair/sumProgress:F)
		(theorem F decAForget ((bound x r set) (e set) (W class) (A B (wff x r)) (h #"A -> B"))
			#"yDecA e W x r A -> yDecA e W x r B"
			'(anim2 @ !! alimi x @ !! alimi r @ imim2i @ imim2i h))
		(theorem F ctrForget ((bound v e set) (A B (wff v e)) (c set) (h #"A -> B"))
			#"c ec. yCtr v e A -> c ec. yCtr v e B"
			'(sylbi ctrMem @ sylibr ctrMem @ anim2 @ !! alimi v @ !! alimi e @ imim2i h))
		(theorem F pub sum_admittedTyped ((V class) (heap asum aret c set))
			#"c ec. sumC V heap asum aret -> c ec. sumTyped V asum aret"
			(fresh
				'(sylbi uMem @ sylibr uMem @ orim1 @ ctrForget @ anim2 @ decAForget @ decAForget @ decAForget
					@ decAForget @ decAForget @ anim2 (La1i tru))))
		(theorem F sumTypedHas ((V class) (asum aret c set))
			#"c ec. sumTyped V asum aret -> yHas (sumD asum aret) c"
			(fresh
				'(sylbi uMem @ eor (sylbi ctrMem @ imp @ hasOf @ sylibr dMem @ orld anl)
					(sylbi ctrMem @ imp @ hasOf @ sylibr dMem @ orrd anl))))
		(theorem F pub sum_admittedLive ((V class) (heap asum aret c set) (hL #"sumLaws V"))
			#"c ec. sumC V heap asum aret -> yLive (yMachine (sumPc V heap asum aret) (sumD asum aret) (sumTyped V asum aret)) c"
			(fresh
				'(rsyl sum_admittedTyped @ Lmpd sumEntryProgress @ !! eximd o @ exp @ sylibr machine_run @
					iand (iand (iand (La1i (sum_jumps hL)) anl) (Lsyl sumTypedHas anl)) (orld anr))))))
