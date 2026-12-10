# Transpiled from R2.3.2/yair/progress.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.3.2 yair progress)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.3.2 yair ops) F) R2.3.2/yair/ops:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/progress.mm1"))
		(import-unit F R2.3.2/yair/ops:F)
		(theorem F existsWith ((bound o set) (G wff) (K (wff o)) (h #"E. o K")) #"G -> E. o (G /\ K)"
			'(mpi h @ !! eximd o ian))
		(theorem F existsBind ((bound o x set) (R (wff x)) (K (wff o x)) (h #"E. o K"))
			#"E. x R -> E. o E. x (R /\ K)"
			'(Lsyl excom @ !! eximi x @ existsWith h))
		(theorem F progress_mk0 ((bound o z set) (K (wff o z)) (h #"E. o K")) #"E. o yMk0 z K"
			'(existsBind h emptySet))
		(theorem F progress_mk ((bound o e set) (a r set) (K (wff o e)) (h #"E. o K")) #"E. o yMk a r e K"
			'(existsBind h orderedPairExists))
		(theorem F progress_jc ((bound o set) (c set)) #"E. o yJc o c"
			(fresh '(existsBind orderedPairExists emptySet)))
		(theorem F pub progress_jump ((bound o set) (v e set)) #"E. o yJmp o v e"
			(fresh '(existsBind progress_jc orderedPairExists)))
		(theorem F existsTag ((bound w set)) #"E. w yT1 w"
			(fresh '(existsBind pairExists emptySet)))
		(theorem F progress_x ((bound o set) (r set)) #"E. o yX o r"
			(fresh '(existsBind (existsBind orderedPairExists pairExists) existsTag)))
		(theorem F progress_a ((bound o set)) #"E. o yA o"
			(fresh '(existsBind (existsBind orderedPairExists emptySet) existsTag)))
		(theorem F pub progress_res ((bound o x set) (G wff) (R (wff x)) (K (wff o x)) (h #"E. o K"))
			#"E. o yRes o G x R K"
			'(cases (Lsyl (!! eximi o orl) @ Lmpd (Lsyl (existsBind h) anr) (Lsyl (!! eximd o ian) anl))
				(Lsyl (!! eximi o orr) (existsWith emptySet))))
		(theorem F pub progress_branch
			((bound o set) (V class) (c set) (A B (wff o)) (ha #"E. o A") (hb #"E. o B"))
			#"E. o yBr V o c A B"
			'(cases (Lsyl (!! eximi o @ orld orl) (existsWith ha)) @ casesd
				(La1i @ Lsyl (!! eximi o @ orld orr) (existsWith hb))
				(exp @ Lsyl (!! eximi o orr) (existsWith emptySet))))
		(theorem F pub progress_exit ((bound o set) (V class) (r set)) #"E. o yExit V o r"
			'(progress_branch progress_x progress_x))
		(theorem F pub progress_assume ((bound o set) (P wff) (K (wff o)) (h #"E. o K")) #"E. o yAssume o P K"
			'(cases (Lsyl (!! eximi o orl) (existsWith h)) (Lsyl (!! eximi o orr) (existsWith progress_a))))
		(theorem F pub progress_have ((bound o set) (K (wff o)) (h #"E. o K")) #"E. o yHave K"
			'(eximi (iand Lid (La1i tru)) h))
		# E is fixed by the program's declared entry signatures (including the hidden state)
		(def F yTypedJump ((P E class) (dummy c d o set)) wff
			#"A. c (c ec. E -> A. o (yRun P c o -> A. d (yJc o d -> d ec. E)))")
		(theorem F typedAt ((P E class) (c o d set))
			#"yTypedJump P E -> c ec. E -> yRun P c o -> yJc o d -> d ec. E"
			(fresh
				'(Lsyl
					(imim2i @ Lsyl (imim2i @ !! get t @ bi1d @ imeqd yJcCong clCong) @ !! get q @ bi1d @ imeqd
						runCongO @ aleqd @ imeq1d yJcCongO) @ !! get a @ bi1d @ imeqd clCong @ aleqd @ imeq1d
					runCongC)))
		(theorem F pub typing_counterexample ((P E class) (c o d set))
			#"c ec. E -> yRun P c o -> yJc o d -> ~ d ec. E -> ~ yTypedJump P E"
			'(exp @ exp @ con3d @ exp @ Lmpd anlr @ Lmpd anllr @ Lmpd an3l @ Lsyl typedAt anr))
		(def F yLive ((P class) (c set) (dummy q set)) wff #"E. q yRun P c q")
		# Dispatch on a shallow relation: no semantics outside validation; an empty primitive transition at live code is UB
		(def F yDispatch ((P D E class) (c o set)) wff
			#"yTypedJump P E /\ c ec. E /\ yHas D c /\ (yRun P c o \/ ~ yLive P c /\ yU o)")
		# Operational graph of the validated program, in the representation used by the block rule
		(def F yMachine ((P D E class) (dummy c o t set)) class
			#"{t | A. c A. o (zOp c o t -> yDispatch P D E c o)}")
		(theorem F machineMem ((bound x q set) (P D E class) (t set))
			#"t ec. yMachine P D E <-> A. x A. q (zOp x q t -> yDispatch P D E x q)"
			(fresh '(clabE @ !! aleqd x @ !! aleqd q @ imeq1d opCongP)))
		(theorem F dispCongC ((P D E class) (c x o set))
			#"c =s x -> (yDispatch P D E c o <-> yDispatch P D E x o)"
			(fresh
				'(aneqd (aneqd (aneq2d clCong) hasCong) @ bitrd (oreq1d runCongC)
					(oreq2d @ aneq1d @ noteqd @ !! exeqd q runCongC))))
		(theorem F dispCongO ((P D E class) (c o q set))
			#"o =s q -> (yDispatch P D E c o <-> yDispatch P D E c q)"
			(fresh '(aneq2d @ bitrd (oreq1d runCongO) (oreq2d @ aneq2d emptyCong))))
		(theorem F pub machine_run ((P D E class) (c o set))
			#"yRun (yMachine P D E) c o <-> yDispatch P D E c o"
			(fresh
				'(ibii
					(!! eex t @ Lmpd anl @ Lsyl (!! get q @ bi1d @ imeqd opCongB dispCongO) @ Lsyl
						(!! get x @ bi1d @ !! aleqd q @ imeqd opCongA dispCongC) @ Lsyl (bi1i machineMem) anr)
					(mpi (!! orderedPairExists t) @ !! eximd t @ exp @ iand anr @ sylibr machineMem @ !! iald
						x @ !! iald q @ exp @ mpbird (Lsyl dispCongC @ Lsyl anl @ sylc opInject anr anlr)
						(mpbird (Lsyl dispCongO @ Lsyl anr @ sylc opInject anr anlr) anll)))))
		(theorem F pub yProgress ((bound o set) (P D E class) (c set))
			#"yTypedJump P E -> c ec. E -> yHas D c -> E. o yRun (yMachine P D E) c o"
			(fresh
				'(exp @ exp @ Lsyl (!! eximi o @ bi2i machine_run) @ existsWith @ ! cases #"yLive P c" _
					(!! eximi o orl) (Lsyl (!! eximi o orr) (existsWith emptySet)))))
		(theorem F reachSub ((bound a b set) (P Q class) (c d set) (hs #"yStep P a b -> yStep Q a b"))
			#"yReach P c d -> yReach Q c d"
			(fresh
				'(!! eximi T @ anim2 @ !! alimi X @ imim2i @ imim1i @ !! alimi a @ imim2i @ !! alimi b @
					imim2i @ imim1i hs)))
		(theorem F rawSub ((bound c o set) (P D E class) (h #"c ec. E -> yHas D c -> yLive P c"))
			#"yRun (yMachine P D E) c o -> yRun P c o"
			'(sylbi machine_run @ Lmpd anr @ Lsyl
				(eord idd (exp @ sylc absurd anrl (Lsyl (imp h) (Lsyl (iand anlr anr) anl)))) anl))
		(def F yBodiesTotal ((P D E class) (dummy c set)) wff #"A. c (c ec. E -> yHas D c -> yLive P c)")
		(theorem F totalAt ((P D E class) (c set) (h #"yBodiesTotal P D E"))
			#"c ec. E -> yHas D c -> yLive P c"
			(fresh '(!! get x (bi1d @ imeqd clCong @ imeqd hasCong @ !! exeqd q runCongC) h)))
		# For bodies total on typed live entries the dispatch fallback is unreachable
		(theorem F pub machine_safe ((P D E C class) (h #"yBodiesTotal P D E") (hs #"ySafe P D C"))
			#"ySafe (yMachine P D E) D C"
			(fresh
				'(ax_gen @ !! iald d @ exp @ Lsyl (con3 @ orim2 @ !! eximi q @ anim1 @ rawSub (totalAt h)) @
					Lmpd (Lsyl (reachSub (!! eximi q @ anim1 @ rawSub (totalAt h))) anr)
					(Lsyl safeAtE (Lsyl (safeE hs) anl)))))
		(theorem F pub exit_onlyBit ((V class) (o r set))
			#"yExit V o r -> yU o \/ (wNum V c1 c1 r \/ wNum V c1 cz r) /\ yX o r"
			'(eori (eori (orrd @ iand (Lsyl orl anl) anr) (orrd @ iand (Lsyl orr anl) anr)) (orld anr)))
		(theorem F pub machine_reject ((P D E class) (c o set))
			#"~ yTypedJump P E -> ~ yRun (yMachine P D E) c o"
			'(con3 @ sylbi machine_run an3l))))
