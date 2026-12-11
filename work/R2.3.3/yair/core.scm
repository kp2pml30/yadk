# Transpiled once from R2.3.3/yair/core.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair core)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair base) F) R2.3.2/yair/base:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/core"))
		(import-unit F R2.3.2/yair/base:F)
		# `Pc` holds pairs `<c, o>`: the block at configuration `c` may end in outcome `o`
		(def F yRun ((Pc class) (c o set) (dummy t set)) wff #"E. t (zOp c o t /\ t ec. Pc)")
		(def F yStep ((Pc class) (c d set) (dummy o set)) wff #"E. o (yRun Pc c o /\ yJc o d)")
		(def F yClosedIn ((Pc class) (T X set) (dummy a b set)) wff
			#"A. a (a es. X -> A. b (b es. T -> yStep Pc a b -> b es. X))")
		# `d` is in every step-closed set containing `c`, closure taken inside some set `T`
		(def F yReach ((Pc class) (c d set) (dummy T X set)) wff
			#"E. T (c es. T /\ A. X (c es. X -> yClosedIn Pc T X -> d es. X))")
		# A configuration `<v, e>` whose address `v` is in `D`
		(def F yHas ((D class) (c set) (dummy e v set)) wff #"E. v E. e (zOp v e c /\ v ec. D)")
		# UB: no code at the address, a UB outcome of the block, or no outcome at all (stuck)
		(def F yBad ((Pc D class) (c set) (dummy o set)) wff
			#"~ yHas D c \/ E. o (yRun Pc c o /\ yU o) \/ ~ E. o yRun Pc c o")
		(def F ySafeAt ((Pc D class) (c set) (dummy d set)) wff #"A. d (yReach Pc c d -> ~ yBad Pc D d)")
		(def F yOK ((Pc D C class) (c set)) wff #"c ec. C \/ ySafeAt Pc D c")
		# Blocks of `P1` admitted by `Cown` have code in `D1`, some outcome, no UB outcome, and jump into `Ct` or a safe configuration of `Pc`
		(def F yChecksL ((P1 D1 Pc D Cown Ct class) (dummy c o x set)) wff
			#"A. c (c ec. Cown -> yHas D1 c /\ E. o yRun P1 c o /\ A. o (yRun P1 c o -> ~ yU o /\ A. x (yJc o x -> yOK Pc D Ct x)))")
		(def F ySafe ((Pc D C class) (dummy c set)) wff #"A. c (c ec. C -> ySafeAt Pc D c)")
		# Semantic code pointer: `a` has code, and every entry in `Q` is safe from `a`
		(def F yCode ((Pc D class) (a set) (Q class) (dummy c x set)) wff
			#"a ec. D /\ A. x (x ec. Q -> A. c (zOp a x c -> ySafeAt Pc D c))")
		# A program given as a formula over address, entry and outcome, read through every decoding
		(def F yProg ((bound v e o set) (P (wff v e o)) (dummy c t set)) class
			#"{t | A. c A. o (zOp c o t -> A. v A. e (zOp v e c -> P))}")
		(def F yCtr ((bound v e set) (C (wff v e)) (dummy c set)) class
			#"{c | E. v E. e zOp v e c /\ A. v A. e (zOp v e c -> C)}")
		(theorem F runCongC ((Pc class) (c c2 o set)) #"c =s c2 -> (yRun Pc c o <-> yRun Pc c2 o)"
			(fresh '(!! exeqd t @ aneq1d opCongA)))
		(theorem F runCongO ((Pc class) (c o o2 set)) #"o =s o2 -> (yRun Pc c o <-> yRun Pc c o2)"
			(fresh '(!! exeqd t @ aneq1d opCongB)))
		(theorem F stepCongL ((Pc class) (c c2 d set)) #"c =s c2 -> (yStep Pc c d <-> yStep Pc c2 d)"
			(fresh '(!! exeqd o @ aneq1d runCongC)))
		(theorem F stepCongR ((Pc class) (c d d2 set)) #"d =s d2 -> (yStep Pc c d <-> yStep Pc c d2)"
			(fresh '(!! exeqd o @ aneq2d yJcCong)))
		(theorem F hasCong ((D class) (c c2 set)) #"c =s c2 -> (yHas D c <-> yHas D c2)"
			(fresh '(!! exeqd v @ !! exeqd e @ aneq1d opCongP)))
		(theorem F badCong ((Pc D class) (c c2 set)) #"c =s c2 -> (yBad Pc D c <-> yBad Pc D c2)"
			(fresh
				'(bitrd (oreq1d @ bitrd (oreq1d (noteqd hasCong)) (oreq2d @ !! exeqd o @ aneq1d runCongC))
					(oreq2d @ noteqd @ !! exeqd o runCongC))))
		(theorem F closedAt0 ((bound y set) (Pc class) (T X a b set))
			#"A. y (y es. T -> yStep Pc a y -> y es. X) -> b es. T -> yStep Pc a b -> b es. X"
			'(!! get y @ bi1d @ imeqd elemEq @ imeqd stepCongR elemEq))
		(theorem F closedAt ((Pc class) (T X a b set))
			#"yClosedIn Pc T X -> a es. X -> b es. T -> yStep Pc a b -> b es. X"
			(fresh '(syl6 closedAt0 @ !! get x @ bi1d @ imeqd elemEq @ !! aleqd y @ imeq2d @ imeq1d stepCongL)))
		(theorem F closedMono ((bound i set) (Pc class) (T U X set))
			#"A. i (i es. T -> i es. U) -> yClosedIn Pc U X -> yClosedIn Pc T X"
			(fresh '(!! alimd a @ imim2d @ !! alimd b @ imim1d @ !! get i @ bi1d @ imeqd elemEq elemEq)))
		(theorem F closedCongX ((Pc class) (T X Y set)) #"X =s Y -> (yClosedIn Pc T X <-> yClosedIn Pc T Y)"
			(fresh '(!! aleqd a @ imeqd elemEq2 @ !! aleqd b @ imeq2d @ imeq2d elemEq2)))
		(theorem F reachAt ((bound X set) (Pc class) (c d T Y set))
			#"A. X (c es. X -> yClosedIn Pc T X -> d es. X) -> c es. Y -> yClosedIn Pc T Y -> d es. Y"
			'(!! get X @ bi1d @ imeqd elemEq2 @ imeqd closedCongX elemEq2))
		(theorem F reachRefl ((Pc class) (c set)) #"yReach Pc c c"
			(fresh '(eximi (iand upLeft (La1i (ax_gen ax_1))) (!! pairExists T))))
		(theorem F consBody ((bound X set) (Pc class) (T U Y a b d set))
			#"zInsert T a U -> yStep Pc a b -> b es. T -> A. X (b es. X -> yClosedIn Pc T X -> d es. X) -> a es. Y -> yClosedIn Pc U Y -> d es. Y"
			(fresh
				'(exp @ exp @ exp @ exp @ exp @ Lmpd
					(Lmpd anr (Lsyl (Lsyl closedMono (!! iald i @ syl5 orl @ bi2d insertAt)) an5l))
					(Lmpd
						(Lmpd an4lr
							(Lmpd (Lmpd (anw3l anr) (Lsyl (syl5 orl (bi2d insertAt)) an5l))
								(Lmpd anlr (Lsyl closedAt anr)))) (Lsyl reachAt (anwll anr))))))
		(theorem F reachCons ((Pc class) (a b d set)) #"yStep Pc a b -> yReach Pc b d -> yReach Pc a d"
			(fresh
				'(Lcom12 @ !! eex T @ exp @ mpi (!! insertExists U) @ !! eximd U @ exp @ iand
					(mpbird (Lsyl insertAt anr) (orrd eqidd))
					(!! iald Y @ Lmpd (Lsyl anr anll) @ Lmpd (Lsyl anl anll) @ Lmpd anlr @ Lsyl consBody anr))))
		(theorem F sepAt ((bound z set) (X T set) (I class) (a set))
			#"A. z (z es. X <-> z es. T /\ z ec. I) -> (a es. X <-> a es. T /\ a ec. I)"
			'(!! get z @ bi1d @ bieqd elemEq (aneqd elemEq clCong)))
		(theorem F reachInd ((bound a b set) (Pc I class) (c d set) (h #"a ec. I -> yStep Pc a b -> b ec. I"))
			#"c ec. I -> yReach Pc c d -> d ec. I"
			(fresh
				'(Lcom12 @ !! eex T @ exp @ mpi (! separate T Y z #"z ec. I") @ Lcom12 @ !! eex Y @ Lcom12 @
					exp @ Lsyl anr @ mpbid (Lsyl sepAt anr) @ Lmpd
					(!! iald a @ exp @ !! iald b @ exp @ exp @ mpbird (Lsyl sepAt (Lsyl anr (Lsyl anl anll)))
						(iand anlr
							(sylc h (Lsyl anr @ mpbid (Lsyl sepAt (Lsyl anr (Lsyl anl anll))) (Lsyl anr anll))
								anr)))
					(Lmpd (mpbird (Lsyl sepAt anr) (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anr anl)))
						(Lsyl reachAt (Lsyl anr (Lsyl anl anl)))))))
		(theorem F reachCongL ((Pc class) (c c2 d set)) #"c =s c2 -> (yReach Pc c d <-> yReach Pc c2 d)"
			(fresh '(!! exeqd T @ aneqd elemEq @ !! aleqd X @ imeq1d elemEq)))
		(theorem F reachCongR ((Pc class) (c d d2 set)) #"d =s d2 -> (yReach Pc c d <-> yReach Pc c d2)"
			(fresh '(!! exeqd T @ aneq2d @ !! aleqd X @ imeq2d @ imeq2d elemEq)))
		(theorem F safeAtCong ((Pc D class) (c c2 set)) #"c =s c2 -> (ySafeAt Pc D c <-> ySafeAt Pc D c2)"
			(fresh '(!! aleqd d @ imeq1d reachCongL)))
		(theorem F okCong ((Pc D C class) (c c2 set)) #"c =s c2 -> (yOK Pc D C c <-> yOK Pc D C c2)"
			'(bitrd (oreq1d clCong) (oreq2d safeAtCong)))
		(theorem F safeAtE ((Pc D class) (c y set)) #"ySafeAt Pc D c -> yReach Pc c y -> ~ yBad Pc D y"
			(fresh '(!! get d @ bi1d @ imeqd reachCongR (noteqd badCong))))
		(theorem F safeStep ((Pc D class) (a b set)) #"ySafeAt Pc D a -> yStep Pc a b -> ySafeAt Pc D b"
			(fresh '(exp @ !! iald y @ exp @ Lmpd (sylc reachCons anlr anr) (Lsyl safeAtE anll))))
		(theorem F safeNotBad ((Pc D class) (c set)) #"ySafeAt Pc D c -> ~ yBad Pc D c"
			'(mpi reachRefl safeAtE))
		(theorem F goodAt ((bound x set) (Pc D C class) (o b set))
			#"A. x (yJc o x -> yOK Pc D C x) -> yJc o b -> yOK Pc D C b"
			'(!! get x @ bi1d @ imeqd yJcCong okCong))
		(theorem F chkAt0 ((bound o x set) (P1 D1 Pc D Cown Ct class) (c set))
			#"yChecksL P1 D1 Pc D Cown Ct -> c ec. Cown -> yHas D1 c /\ E. o yRun P1 c o /\ A. o (yRun P1 c o -> ~ yU o /\ A. x (yJc o x -> yOK Pc D Ct x))"
			(fresh
				'(!! get z @ bi1d @ imeqd clCong @ aneqd (aneqd hasCong @ exeqd runCongC) @ aleqd @ imeq1d
					runCongC)))
		(theorem F chkAt1 ((bound x set) (P1 D1 Pc D Cown Ct class) (c o set))
			#"yChecksL P1 D1 Pc D Cown Ct -> c ec. Cown -> yRun P1 c o -> ~ yU o /\ A. x (yJc o x -> yOK Pc D Ct x)"
			(fresh
				'(syl6
					(Lsyl
						(!! get y @ bi1d @ imeqd runCongO @ aneqd (noteqd emptyCong) @ aleqd @ imeq1d yJcCongO)
						anr) chkAt0)))
		(theorem F admStep ((Pc D C class) (c d set) (h #"yChecksL Pc D Pc D C C"))
			#"c ec. C -> yStep Pc c d -> yOK Pc D C d"
			(fresh
				'(Lcom12 @ !! eex o @ Lcom12 @ exp @ sylc goodAt (Lsyl anr @ Lmpd anrl @ Lsyl (chkAt1 h) anl)
					anrr)))
		(theorem F admNotBad ((Pc D C class) (c set) (h #"yChecksL Pc D Pc D C C"))
			#"c ec. C -> ~ yBad Pc D c"
			(fresh
				'(sylibr notor @ iand
					(sylibr notor @ iand (Lsyl notnot1 @ Lsyl anll (chkAt0 h))
						(!! nexd o @ sylibr notan2 @ syl6 anl (chkAt1 h)))
					(Lsyl notnot1 @ Lsyl anlr (chkAt0 h)))))
		(theorem F invMem ((bound z set) (Pc D C class) (b set)) #"b ec. {z | yOK Pc D C z} <-> yOK Pc D C b"
			'(clabE okCong))
		(theorem F invClosed ((bound z set) (Pc D C class) (a b set) (h #"yChecksL Pc D Pc D C C"))
			#"a ec. {z | yOK Pc D C z} -> yStep Pc a b -> b ec. {z | yOK Pc D C z}"
			'(sylbi invMem @ syl6 (bi2i invMem) @ eori (admStep h) (syl6 orr safeStep)))
		# The block rule: contracts checked per block give safety of the program
		(theorem F pub yBlockRule ((Pc D C class) (h #"yChecksL Pc D Pc D C C")) #"ySafe Pc D C"
			(fresh
				'(ax_gen @ !! iald d @ exp @ Lsyl (eori (admNotBad h) safeNotBad) @ Lsyl (bi1i invMem) @ sylc
					(reachInd (invClosed h)) (Lsyl (bi2i invMem) (Lsyl orl anl)) anr)))
		(theorem F safeE ((Pc D C class) (c set)) #"ySafe Pc D C -> c ec. C -> ySafeAt Pc D c"
			(fresh '(!! get z @ bi1d @ imeqd clCong safeAtCong)))
		# Corollary: once a program is safe, every block address is a code pointer for the entries its contract admits
		(theorem F pub yCodeOf
			((bound x c set) (Pc D C Q class) (a set) (hs #"ySafe Pc D C") (hd #"a ec. D")
				(hq #"x ec. Q -> zOp a x c -> c ec. C"))
			#"yCode Pc D a Q"
			'(iani hd @ ax_gen @ !! iald c @ syl6 (safeE hs) hq))
		(theorem F uMem ((bound z set) (C1 C2 class) (c set))
			#"c ec. {z | z ec. C1 \/ z ec. C2} <-> c ec. C1 \/ c ec. C2"
			'(clabE @ bitrd (oreq1d clCong) (oreq2d clCong)))
		(theorem F okMono ((bound x set) (Pc D T U class) (h #"x ec. T -> x ec. U"))
			#"yOK Pc D T x -> yOK Pc D U x"
			'(orim1 h))
		(theorem F linkPart
			((bound c o x set) (P1 D1 Pc D C1 T1 U class) (h1 #"yChecksL P1 D1 Pc D C1 T1")
				(a1 #"c ec. C1 -> yRun Pc c o -> yRun P1 c o") (b1 #"yHas D1 c -> yRun P1 c o -> yRun Pc c o")
				(d1 #"yHas D1 c -> yHas D c") (t1 #"x ec. T1 -> x ec. U"))
			#"c ec. C1 -> yHas D c /\ E. o yRun Pc c o /\ A. o (yRun Pc c o -> ~ yU o /\ A. x (yJc o x -> yOK Pc D U x))"
			(fresh
				'(iand
					(iand (Lsyl d1 @ Lsyl anll (chkAt0 h1))
						(sylc (!! eximd o b1) (Lsyl anll (chkAt0 h1)) (Lsyl anlr (chkAt0 h1)))) @ iald @ exp @
					Lsyl (anim2 @ alimi @ imim2i @ okMono t1) @ sylc (chkAt1 h1) anl (sylc a1 anl anr))))
		# Linking (Y11.2): two modules checked against contracts only give safety of their union
		(theorem F pub yLink
			((bound c o x z set) (P1 D1 P2 D2 Pc D C1 C2 T1 T2 class) (h1 #"yChecksL P1 D1 Pc D C1 T1")
				(h2 #"yChecksL P2 D2 Pc D C2 T2") (a1 #"c ec. C1 -> yRun Pc c o -> yRun P1 c o")
				(a2 #"c ec. C2 -> yRun Pc c o -> yRun P2 c o") (b1 #"yHas D1 c -> yRun P1 c o -> yRun Pc c o")
				(b2 #"yHas D2 c -> yRun P2 c o -> yRun Pc c o") (d1 #"yHas D1 c -> yHas D c")
				(d2 #"yHas D2 c -> yHas D c") (t1 #"x ec. T1 -> x ec. C1 \/ x ec. C2")
				(t2 #"x ec. T2 -> x ec. C1 \/ x ec. C2"))
			#"ySafe Pc D {z | z ec. C1 \/ z ec. C2}"
			(fresh
				'(yBlockRule @ ax_gen @ Lsyl
					(eori (linkPart h1 a1 b1 d1 (sylibr uMem t1)) (linkPart h2 a2 b2 d2 (sylibr uMem t2)))
					(bi1i uMem))))))
