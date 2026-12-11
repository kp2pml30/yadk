# Transpiled once from R2.3.3/yair/bridge.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair bridge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair core) F) R2.3.3/yair/core:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/bridge"))
		(import-unit F R2.3.3/yair/core:F)
		(theorem F ex2E ((bound x r set) (B (wff x r)) (g wff)) #"A. x A. r (B -> g) -> E. x E. r B -> g"
			'(syl6 (!! eex x @ !! eex r Lid) (Lsyl exim (alimi exim))))
		(theorem F ctrMem ((bound v e set) (C (wff v e)) (c set))
			#"c ec. yCtr v e C <-> E. v E. e zOp v e c /\ A. v A. e (zOp v e c -> C)"
			(fresh
				'(clabE @ aneqd (!! exeqd v @ !! exeqd e opCongP) (!! aleqd v @ !! aleqd e @ imeq1d opCongP))))
		(theorem F progMem ((bound v e o c2 set) (P (wff v e o)) (t set))
			#"t ec. yProg v e o P <-> A. c2 A. o (zOp c2 o t -> A. v A. e (zOp v e c2 -> P))"
			(fresh '(clabE @ !! aleqd c2 @ !! aleqd o @ imeq1d opCongP)))
		(theorem F liveLift ((bound e set) (G wff) (P (wff e))) #"(G -> A. e P) -> A. e (G -> P)"
			'(cases (exp @ Lsyl (alimi ax_1) (Lmpd anl anr)) (a1d @ iald absurd)))
		(theorem F liveDecode ((bound v e set) (P (wff v e)) (a b d set))
			#"zOp a b d -> A. v (v =s a -> A. e (e =s b -> P)) -> A. v A. e (zOp v e d -> P)"
			'(!! alimd v @ syl5 liveLift @ !! alimd e @ exp @ exp @ Lmpd (Lsyl anr @ sylc opInject anr anll) @
				Lmpd (Lsyl anl @ sylc opInject anr anll) anlr))
		(theorem F liveExAl ((bound x set) (p (wff x))) #"E. x A. x p -> A. x p"
			'(sylbi df_ex (Lcon1 ax_10)))
		(theorem F livePin ((bound v e set) (P (wff v e)) (a b c set))
			#"zOp a b c -> v =s a -> e =s b -> P -> A. v A. e (zOp v e c -> P)"
			'(exp @ exp @ exp @ sylc liveDecode an3l (sylc ax_12 anllr (sylc ax_12 anlr anr))))
		(theorem F liveSwap ((bound v e o set) (P (wff v e o)) (a b c set))
			#"zOp a b c -> A. v A. e (zOp v e c -> E. o P) -> E. o A. v A. e (zOp v e c -> P)"
			'(exp @ Lsyl (Lsyl (!! eximi o liveExAl) excom) @ Lsyl (mpi ax_6 exim) @ Lsyl
				(!! alimi v @ imim2i @ Lsyl
					(Lsyl (!! eximi o @ Lsyl alcom @ Lsyl liveExAl @ eximi alcom) excom) (mpi ax_6 exim)) @
				Lsyl (!! alimi v @ Lcom12 @ !! alimd e @ Lcom12 Lid) @ imp @ !! alimd v @ !! alimd e @ exp @
				exp @ exp @ Lmpd (Lmpd (mpbird (Lsyl opCongA anlr) @ mpbird (Lsyl opCongB anr) an3l) anllr) @
				Lmpd anr @ Lmpd anlr @ Lsyl (exp @ exp @ !! eximd o @ imp @ imp livePin) an3l))
		(theorem F liveRun ((bound v e o set) (P (wff v e o)) (c q set))
			#"A. o (o =s q -> A. v A. e (zOp v e c -> P)) -> yRun (yProg v e o P) c q"
			(fresh
				'(mpi (!! orderedPairExists t) @ !! eximd t @ exp @ iand anr @ sylibr progMem @ !! iald c2 @
					Lmpd anr @ Lsyl
					(Lcom12 @ !! alimd o @ exp @ exp @ mpbird
						(Lsyl (!! aleqd v @ !! aleqd e @ imeq1d opCongP) (Lsyl anl @ sylc opInject anr anll))
						(Lmpd (Lsyl anr @ sylc opInject anr anll) anlr)) anl)))
		(theorem F liveEx2 ((bound v e set) (a b c set)) #"zOp a b c -> E. v E. e zOp v e c"
			'(!! put v @ exp @ !! put e @ exp @ mpbird (Lsyl opCongA anrl) (mpbird (Lsyl opCongB anl) anrr)))
		# A block whose contract-side decoding admits an outcome of the formula has a run
		(theorem F liveCtr ((bound v e o q set) (P (wff v e o)) (C (wff v e)) (c set) (hl #"C -> E. o P"))
			#"E. v E. e zOp v e c /\ A. v A. e (zOp v e c -> C) -> E. q yRun (yProg v e o P) c q"
			(fresh
				'(sylc ex2E
					(Lsyl
						(!! iald a @ !! iald b @ Lcom12 @ syl6
							(Lsyl (!! eximi q liveRun) @ Lsyl (Lsyl (!! eximi q liveExAl) excom)
								(!! eximi o @ !! put q (Lsyl ax_12 eqcom))) liveSwap)
						(Lsyl (!! alimi v @ !! alimi e @ imim2i hl) anr))
					(Lsyl (!! eex v @ !! eex e @ !! liveEx2 a b) anl))))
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
				(hl #"C -> E. o P") (hb #"C -> P -> ~ yU o /\ A. x (yJc o x -> yOK Pc D Ct x)"))
			#"yChecksL (yProg v e o P) D1 Pc D (yCtr v e C) Ct"
			(fresh
				'(ax_gen @ sylbi ctrMem @ iand (iand (imp @ hasOf hd) (liveCtr hl)) @ iald @ Lcom12 @ !! eex t
					@ Lcom12 @ exp @ Lmpd anrl @ Lsyl (!! get o @ bi1d @ imeqd opCongB goodCong) @ Lmpd
					(Lsyl progAll anrr) (Lsyl (!! alimd o @ perO hb) anl))))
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
			(fresh '(!! eximd t @ exp @ iand anrl @ Lmpd anrr @ Lmpd anrl @ Lsyl (progAgree h) anl)))
		(theorem F agreeAll
			((bound v e o set) (P P1 (wff v e o)) (Q (wff v e)) (c q t c2 set) (h #"Q -> P -> P1"))
			#"zOp c q t /\ zOp c2 o t -> A. v A. e (zOp v e c -> Q) -> A. v A. e (zOp v e c2 -> P) -> A. v A. e (zOp v e c2 -> P1)"
			'(syl6 alim @ !! alimd v @ syl6 alim @ !! alimd e @ exp @ exp @ exp @ sylc h
				(Lmpd (mpbid (Lsyl opCongP @ Lsyl anl @ sylc opInject (Lsyl anr an3l) (Lsyl anl an3l)) anr)
					anllr) (Lmpd anr anlr)))
		(theorem F progAgreeAll
			((bound v e o set) (P P1 (wff v e o)) (Q (wff v e)) (c q t set) (h #"Q -> P -> P1"))
			#"A. v A. e (zOp v e c -> Q) -> zOp c q t -> t ec. yProg v e o P -> t ec. yProg v e o P1"
			'(exp @ syl5bi progMem @ syl6ibr progMem @ !! alimd c2 @ !! alimd o @ exp @ exp @ Lmpd
				(Lmpd anr anlr) @ Lmpd (Lsyl anl anll) @ Lsyl (agreeAll h) (iand (Lsyl anr anll) anr)))
		# A program agrees with a module on the entries that the module's contract admits
		(theorem F pub yRunAgreeC
			((bound v e o set) (P P1 (wff v e o)) (Q (wff v e)) (c q set) (h #"Q -> P -> P1"))
			#"c ec. yCtr v e Q -> yRun (yProg v e o P) c q -> yRun (yProg v e o P1) c q"
			(fresh
				'(sylbi ctrMem @ Lsyl
					(!! eximd t @ exp @ iand anrl @ Lmpd anrr @ Lmpd anrl @ Lsyl (progAgreeAll h) anl) anr)))))
