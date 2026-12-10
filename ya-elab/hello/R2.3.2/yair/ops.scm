# Transpiled from R2.3.2/yair/ops.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.3.2 yair ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.3.2 yair word) F) R2.3.2/yair/word:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/ops.mm1"))
		(import-unit F R2.3.2/yair/word:F)
		# Opaque value types (code values, memories): the core sees no structure, equality or width on them
		(def F yAnyT ((dummy x set)) class #"{x | T.}")
		# Block parameters: an entry is a list `<x, r>`, nil is empty; a malformed entry has no execution
		(def F yDec ((e set) (W class) (bound x r set) (K (wff x r))) wff
			#"E. x E. r (zOp x r e /\ x ec. W /\ K)")
		(def F yNil ((e set) (K wff)) wff #"zEmpty e /\ K")
		# The same decoding on the contract side, read through every decoding
		(def F yDecA ((e set) (W class) (bound x r set) (K (wff x r))) wff
			#"E. x E. r (zOp x r e /\ x ec. W) /\ A. x A. r (zOp x r e -> x ec. W -> K)")
		(def F yNilA ((e set) (K wff)) wff #"zEmpty e /\ K")
		# Op declaration form (Y10.1): obligation `G`, transition `R`; UB when `G` fails or no result exists
		(def F yRes ((o set) (G wff) (bound x set) (R K (wff x))) wff
			#"G /\ E. x (R /\ K) \/ ~ (G /\ E. x R) /\ yU o")
		(def F yConst ((V N L class) (o set) (bound x set) (K (wff x))) wff #"yRes o T. x (wNum V N L x) K")
		# `addr b`: the link-time code value `a`
		(def F yAddr ((o a set) (bound x set) (K (wff x))) wff #"yRes o T. x (x =s a) K")
		(def F yChoose ((V N class) (o set) (bound x set) (P K (wff x))) wff #"yRes o T. x (wW V N x /\ P) K")
		(def F yAssume ((o set) (P K wff)) wff #"P /\ K \/ ~ P /\ yA o")
		(def F yHave ((K wff)) wff #"K /\ T.")
		(def F yBr ((V class) (o c set) (K1 K2 wff)) wff
			#"wNum V c1 c1 c /\ K1 \/ wNum V c1 cz c /\ K2 \/ ~ wNum V c1 c1 c /\ ~ wNum V c1 cz c /\ yU o")
		# Building an entry for a jump
		(def F yMk0 ((bound z set) (K (wff z))) wff #"E. z (zEmpty z /\ K)")
		(def F yMk ((a r set) (bound e set) (K (wff e))) wff #"E. e (zOp a r e /\ K)")
		# `jump` and `jump-indirect` have the same raw semantics: go to the code value `v`
		(def F yJmp ((o v e set) (dummy c set)) wff #"E. c (zOp v e c /\ yJc o c)")
		(def F yExit ((V class) (o r set)) wff #"yBr V o r (yX o r) (yX o r)")
		# Raw graph membership; ambiguous keys do not denote a cell in a YAIR partial map
		(def F yByte ((h q b set) (dummy t set)) wff #"E. t (zOp q b t /\ t es. h)")
		(def F yOctet ((h q b set) (dummy u set)) wff #"yByte h q b /\ A. u (yByte h q u -> u =s b)")
		(def F yMapped ((V class) (h q set) (dummy b set)) wff #"E. b (yOctet h q b /\ wW V c8 b)")
		(def F yInSpan ((V N class) (p n q set) (dummy d set)) wff
			#"wW V N q /\ E. d (wSub V N q p d /\ wLt V N d n)")
		# `n` octets from `p`, modulo the address width; sequential model: writable = readable
		(def F yReadable ((V N class) (h p n set) (dummy q set)) wff
			#"A. q (yInSpan V N p n q -> yMapped V h q)")
		# Little endian: octet `i` of the result is the byte at `a + i`
		(def F yLoadV ((V N W class) (h a k x set) (dummy b i q set)) wff
			#"wW V W x /\ A. i (wLt V N i k -> E. q E. b (wAdd V N a i q /\ yOctet h q b /\ wByte V W x i b))")
		# What a block outcome must satisfy
		(def F yGood ((Pc D Ct class) (o set) (dummy x set)) wff #"~ yU o /\ A. x (yJc o x -> yOK Pc D Ct x)")
		(theorem F wpRes
			((bound x set) (o set) (G0 wff) (R K (wff x)) (F Gl wff) (hg #"F -> G0") (he #"F -> E. x R")
				(h #"F -> R -> K -> Gl"))
			#"F -> yRes o G0 x R K -> Gl"
			'(eord (Lcom12 @ Lsyl (!! eex x @ Lcom12 @ impd h) anr)
				(exp @ sylc absurd anrl (Lsyl (iand hg he) anl))))
		(theorem F wpTaut ((F Z W Kp Kb Gl wff) (h #"F -> Z -> W -> Kp -> Kb -> Gl"))
			#"F -> (Z -> W -> Kp) -> Z /\ W /\ Kb -> Gl"
			'(exp @ exp @ Lmpd (Lsyl anr anr) @ Lmpd
				(Lmpd (Lsyl anr @ Lsyl anl anr) (Lmpd (Lsyl anl @ Lsyl anl anr) anlr)) @ Lmpd
				(Lsyl anr @ Lsyl anl anr) @ Lmpd (Lsyl anl @ Lsyl anl anr) @ Lsyl h anll))
		(theorem F wpDec
			((bound x r set) (e set) (W class) (Kp Kb (wff x r)) (F Gl wff)
				(h #"F -> zOp x r e -> x ec. W -> Kp -> Kb -> Gl"))
			#"F -> yDecA e W x r Kp -> yDec e W x r Kb -> Gl"
			'(exp @ Lsyl ex2E @ sylc (!! al2imi x @ !! al2imi r @ wpTaut h) (Lsyl (Lsyl ial ial) anl)
				(Lsyl anr anr)))
		(theorem F wpNil ((e set) (Kp Kb F Gl wff) (h #"F -> Kp -> Kb -> Gl"))
			#"F -> yNilA e Kp -> yNil e Kb -> Gl"
			'(exp @ exp @ Lmpd (Lsyl anr anr) @ Lmpd (Lsyl anrr anl) @ Lsyl h anll))
		(theorem F wpMk0 ((bound z set) (K (wff z)) (F Gl wff) (h #"F -> zEmpty z -> K -> Gl"))
			#"F -> yMk0 z K -> Gl"
			'(Lcom12 @ !! eex z @ Lcom12 @ impd h))
		(theorem F wpMk ((bound e set) (a r set) (K (wff e)) (F Gl wff) (h #"F -> zOp a r e -> K -> Gl"))
			#"F -> yMk a r e K -> Gl"
			'(Lcom12 @ !! eex e @ Lcom12 @ impd h))
		(theorem F wpBr
			((V class) (o c set) (K1 K2 F Gl wff) (h1 #"F -> wNum V c1 c1 c -> K1 -> Gl")
				(h2 #"F -> wNum V c1 cz c -> K2 -> Gl") (hb #"F -> wNum V c1 c1 c \/ wNum V c1 cz c"))
			#"F -> yBr V o c K1 K2 -> Gl"
			'(eord (eord (impd h1) (impd h2)) (exp @ sylc absurd (sylibr notor @ Lsyl anl anr) (Lsyl hb anl))))
		(theorem F wpAssume ((o set) (P K F Gl wff) (h #"F -> P -> K -> Gl") (ha #"F -> yA o -> Gl"))
			#"F -> yAssume o P K -> Gl"
			'(eord (impd h) (exp @ Lmpd anrr (Lsyl ha anl))))
		(theorem F wpHave ((P K F Gl wff) (hp #"F -> P") (h #"F -> P -> K -> Gl")) #"F -> yHave K -> Gl"
			'(Lmpd hp (syl6 (imim1i anl) h)))
		(theorem F wpJmp
			((bound c set) (Pc D Ct class) (o v e set) (F wff) (h #"F -> zOp v e c -> yOK Pc D Ct c"))
			#"F -> yJmp o v e -> yGood Pc D Ct o"
			'(Lcom12 @ !! eex c @ Lcom12 @ exp @ iand (Lsyl yJcNotU anrr) @ !! iald x @ exp @ mpbid
				(Lsyl okCong @ sylc yJcInj (Lsyl anrr anl) anr) (Lmpd (Lsyl anrl anl) (Lsyl h @ Lsyl anl anl))))
		(theorem F pub wpExit ((V Pc D Ct class) (o r set))
			#"wNum V c1 c1 r \/ wNum V c1 cz r -> yExit V o r -> yGood Pc D Ct o"
			(fresh '(wpBr (La1i @ La1i yXGood) (La1i @ La1i yXGood) Lid)))
		(theorem F wpExitZero ((V Pc D Ct class) (o r set))
			#"wNum V c1 cz r -> yExit V o r -> yGood Pc D Ct o"
			'(Lsyl wpExit orr))
		(theorem F wpFail ((Pc D Ct class) (o set) (F wff)) #"F -> yA o -> yGood Pc D Ct o"
			(fresh '(La1i yAGood)))
		# Entry construction meets the contract-side decoding
		(theorem F ex2Put ((bound x r set) (a b e set) (W class))
			#"zOp a b e -> a ec. W -> E. x E. r (zOp x r e /\ x ec. W)"
			'(exp @ !! put x @ exp @ !! put r @ exp @ iand
				(mpbird (Lsyl opCongA anrl) (mpbird (Lsyl opCongB anl) (Lsyl anl anrr)))
				(mpbird (Lsyl clCong anrl) (Lsyl anr anrr))))
		(theorem F decAOf
			((bound x r set) (e a b set) (W class) (K (wff x r)) (F wff) (hw #"F -> a ec. W")
				(h #"F -> x =s a -> r =s b -> K"))
			#"F -> zOp a b e -> yDecA e W x r K"
			'(exp @ iand (sylc ex2Put anr (Lsyl hw anl)) @ !! iald x @ !! iald r @ exp @ exp @ Lmpd
				(Lsyl anr @ sylc opInject anlr (Lsyl anr anll)) @ Lmpd
				(Lsyl anl @ sylc opInject anlr (Lsyl anr anll)) @ Lsyl h @ Lsyl anl anll))
		(theorem F nilAOf ((e set) (K F wff) (hk #"F -> K")) #"F -> zEmpty e -> yNilA e K"
			'(exp @ iand anr (Lsyl hk anl)))
		(theorem F decACongE ((bound x r set) (e e2 set) (W class) (K (wff x r)))
			#"e =s e2 -> (yDecA e W x r K <-> yDecA e2 W x r K)"
			'(aneqd (!! exeqd x @ !! exeqd r @ aneq1d opCongP) (!! aleqd x @ !! aleqd r @ imeq1d opCongP)))))
