# Transpiled once from R2.3.3/yair/progress.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair progress)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair ops) F) R2.3.3/yair/ops:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/progress"))
		(import-unit F R2.3.3/yair/ops:F)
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
			'(!! existsBind _ aux1 orderedPairExists emptySet))
		(theorem F pub progress_jump ((bound o set) (v e set)) #"E. o yJmp o v e"
			'(!! existsBind _ aux1 progress_jc orderedPairExists))
		(theorem F existsTag ((bound w set)) #"E. w yT1 w"
			'(!! existsBind _ aux1 pairExists emptySet))
		(theorem F progress_x ((bound o set) (r set)) #"E. o yX o r"
			'(!! existsBind _ aux1 (!! existsBind _ aux2 orderedPairExists pairExists) existsTag))
		(theorem F progress_a ((bound o set)) #"E. o yA o"
			'(!! existsBind _ aux1 (!! existsBind _ aux2 orderedPairExists emptySet) existsTag))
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
			'(Lsyl
				(imim2i @ Lsyl (imim2i @ !! get t @ bi1d @ imeqd yJcCong clCong) @ !! get q @ bi1d @ imeqd
					runCongO @ aleqd @ imeq1d yJcCongO) @ !! get a @ bi1d @ imeqd clCong @ aleqd @ imeq1d
				runCongC))
		(theorem F pub typing_counterexample ((P E class) (c o d set))
			#"c ec. E -> yRun P c o -> yJc o d -> ~ d ec. E -> ~ yTypedJump P E"
			'(exp @ exp @ con3d @ exp @ Lmpd anlr @ Lmpd anllr @ Lmpd an3l @ Lsyl typedAt anr))
		(def F yLive ((P class) (c set) (dummy q set)) wff #"E. q yRun P c q")
		(theorem F pub exit_onlyBit ((V class) (o r set))
			#"yExit V o r -> yU o \/ (wNum V c1 c1 r \/ wNum V c1 cz r) /\ yX o r"
			'(eori (eori (orrd @ iand (Lsyl orl anl) anr) (orrd @ iand (Lsyl orr anl) anr)) (orld anr)))))
