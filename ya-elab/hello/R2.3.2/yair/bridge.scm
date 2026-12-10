# Transpiled from R2.3.2/yair/bridge.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.3.2 yair bridge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.3.2 yair core) F) R2.3.2/yair/core:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/bridge.mm1"))
		(import-unit F R2.3.2/yair/core:F)
		(theorem F ex2E ((bound x r set) (B (wff x r)) (g wff)) #"A. x A. r (B -> g) -> E. x E. r B -> g"
			'(syl6 (!! eex x @ !! eex r Lid) (Lsyl exim (alimi exim))))
		(theorem F ctrMem ((bound v e set) (C (wff v e)) (c set))
			#"c ec. yCtr v e C <-> E. v E. e zOp v e c /\ A. v A. e (zOp v e c -> C)"
			(fresh
				'(clabE @ aneqd (!! exeqd v @ !! exeqd e opCongP) (!! aleqd v @ !! aleqd e @ imeq1d opCongP))))
		(theorem F progMem ((bound v e o c2 set) (P (wff v e o)) (t set))
			#"t ec. yProg v e o P <-> A. c2 A. o (zOp c2 o t -> A. v A. e (zOp v e c2 -> P))"
			(fresh '(clabE @ !! aleqd c2 @ !! aleqd o @ imeq1d opCongP)))
		(theorem F hasOf ((bound v e set) (C (wff v e)) (D1 class) (c set) (hd #"C -> v ec. D1"))
			#"E. v E. e zOp v e c -> A. v A. e (zOp v e c -> C) -> yHas D1 c"
			'(Lcom12 @ Lsyl (Lsyl exim @ alimi exim) @ alimi @ alimi @ Lsyl (exp @ iand anr @ Lmpd anr anl) @
				imim2i hd))
		(theorem F goodCong ((bound x set) (Pc D Ct class) (o q set))
			#"o =s q -> ((~ yU o /\ A. x (yJc o x -> yOK Pc D Ct x)) <-> (~ yU q /\ A. x (yJc q x -> yOK Pc D Ct x)))"
			'(aneqd (noteqd emptyCong) (!! aleqd x @ imeq1d yJcCongO)))
		(theorem F progAll ((bound v e o set) (P (wff v e o)) (c t set))
			#"t ec. yProg v e o P -> A. o (zOp c o t -> A. v A. e (zOp v e c -> P))"
			(fresh
				'(sylbi progMem @ !! get c2 @ bi1d @ !! aleqd o @ imeqd opCongA @ !! aleqd v @ !! aleqd e @
					imeq1d opCongP)))
		(theorem F perO
			((bound v e o x set) (P (wff v e o)) (C (wff v e)) (Pc D Ct class) (c t set)
				(hb #"C -> P -> ~ yU o /\ A. x (yJc o x -> yOK Pc D Ct x)"))
			#"(E. v E. e zOp v e c /\ A. v A. e (zOp v e c -> C)) -> (zOp c o t -> A. v A. e (zOp v e c -> P)) -> zOp c o t -> ~ yU o /\ A. x (yJc o x -> yOK Pc D Ct x)"
			'(exp @ exp @ sylc ex2E
				(sylc (!! al2imi v @ !! al2imi e @ exp @ exp @ sylc hb (Lmpd anr anll) (Lmpd anr anlr))
					(Lsyl anr anll) (Lmpd anr anlr)) (Lsyl anl anll)))
		# Bridge: a block obligation stated as a formula over address, entry and outcome gives the class-level check
		(theorem F pub yCheckWff
			((bound v e o x set) (P (wff v e o)) (C (wff v e)) (D1 Pc D Ct class) (hd #"C -> v ec. D1")
				(hb #"C -> P -> ~ yU o /\ A. x (yJc o x -> yOK Pc D Ct x)"))
			#"yChecksL (yProg v e o P) D1 Pc D (yCtr v e C) Ct"
			(fresh
				'(ax_gen @ sylbi ctrMem @ iand (imp @ hasOf hd) @ iald @ Lcom12 @ !! eex t @ Lcom12 @ exp @
					Lmpd anrl @ Lsyl (!! get o @ bi1d @ imeqd opCongB goodCong) @ Lmpd (Lsyl progAll anrr)
					(Lsyl (!! alimd o @ perO hb) anl))))
		(theorem F hasAt ((D class) (c v e set)) #"yHas D c -> zOp v e c -> v ec. D"
			(fresh '(!! eex a @ !! eex b @ exp @ mpbid (Lsyl clCong @ Lsyl anl @ sylc opInject anll anr) anlr)))
		(theorem F agreeIn
			((bound v e o set) (P P1 (wff v e o)) (D1 class) (c q t c2 set) (h #"v ec. D1 -> P -> P1"))
			#"yHas D1 c /\ zOp c q t /\ zOp c2 o t -> (zOp v e c2 -> P) -> (zOp v e c2 -> P1)"
			'(exp @ exp @ sylc h
				(sylc hasAt (Lsyl anl @ Lsyl anl anll)
					(mpbid
						(Lsyl opCongP @ Lsyl anl @ sylc opInject (Lsyl anr anll) (Lsyl anr @ Lsyl anl anll))
						anr)) (Lmpd anr anlr)))
		(theorem F progAgree
			((bound v e o set) (P P1 (wff v e o)) (D1 class) (c q t set) (h #"v ec. D1 -> P -> P1"))
			#"yHas D1 c -> zOp c q t -> t ec. yProg v e o P -> t ec. yProg v e o P1"
			'(exp @ syl5bi progMem @ syl6ibr progMem @ !! alimd c2 @ !! alimd o @ exp @ exp @ Lmpd
				(Lmpd anr anlr) (Lsyl (!! alimd v @ !! alimd e @ agreeIn h) (iand anll anr))))
		# A program restricted to the addresses of a module behaves as the module
		(theorem F pub yRunAgree
			((bound v e o set) (P P1 (wff v e o)) (D1 class) (c q set) (h #"v ec. D1 -> P -> P1"))
			#"yHas D1 c -> yRun (yProg v e o P) c q -> yRun (yProg v e o P1) c q"
			(fresh '(!! eximd t @ exp @ iand anrl @ Lmpd anrr @ Lmpd anrl @ Lsyl (progAgree h) anl)))))
