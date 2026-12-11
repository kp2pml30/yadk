# Transpiled once from R2.3.3/yair/stateCore.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair stateCore)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair ops) F) R2.3.3/yair/ops:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/stateCore"))
		(import-unit F R2.3.3/yair/ops:F)
		# A singleton state trailer; each state_arg prepends one visible argument
		(def F state_tail ((w set) (dummy e n set)) class #"{e | E. n (zEmpty n /\ zOp w n e)}")
		(def F state_arg ((X class) (dummy e r v set)) class #"{e | E. v E. r (zOp v r e /\ r ec. X)}")
		# W is the set of configurations whose current world satisfies the invariant
		(def F state_safe ((Pc D C W class) (dummy a b set)) wff
			#"ySafe Pc D C /\ A. a A. b (a ec. W -> yReach Pc a b -> b ec. W)")
		(theorem F pub state_safeAt ((Pc D C W class) (a b set) (h #"state_safe Pc D C W"))
			#"a ec. W -> yReach Pc a b -> b ec. W"
			(fresh
				'(ax_mp (ax_mp (anr h) (!! get x @ bi1d @ aleqd @ imeqd clCong @ imeq1d reachCongL))
					(!! get y @ bi1d @ imeq2d @ imeqd reachCongR clCong))))
		(theorem F pub state_blockRule
			((bound a b set) (Pc D C W class) (h #"yChecksL Pc D Pc D C C")
				(f #"a ec. W -> yStep Pc a b -> b ec. W"))
			#"state_safe Pc D C W"
			(fresh '(iani (yBlockRule h) (ax_gen @ ax_gen @ reachInd f))))
		(theorem F stateLinkClosed
			((bound a b c o x z set) (P1 D1 P2 D2 Pc D C1 C2 T1 T2 W class) (h1 #"yChecksL P1 D1 Pc D C1 T1")
				(h2 #"yChecksL P2 D2 Pc D C2 T2") (a1 #"c ec. C1 -> yRun Pc c o -> yRun P1 c o")
				(a2 #"c ec. C2 -> yRun Pc c o -> yRun P2 c o") (b1 #"yHas D1 c -> yRun P1 c o -> yRun Pc c o")
				(b2 #"yHas D2 c -> yRun P2 c o -> yRun Pc c o") (d1 #"yHas D1 c -> yHas D c")
				(d2 #"yHas D2 c -> yHas D c") (t1 #"x ec. T1 -> x ec. C1 \/ x ec. C2")
				(t2 #"x ec. T2 -> x ec. C1 \/ x ec. C2") (f #"a ec. W -> yStep Pc a b -> b ec. W"))
			#"state_safe Pc D {z | z ec. C1 \/ z ec. C2} W"
			(fresh
				'(state_blockRule
					(ax_gen @ Lsyl
						(eori (linkPart h1 a1 b1 d1 (sylibr uMem t1)) (linkPart h2 a2 b2 d2 (sylibr uMem t2)))
						(bi1i uMem)) f)))
		(theorem F stateTailMem ((bound n set) (e w set))
			#"e ec. state_tail w <-> E. n (zEmpty n /\ zOp w n e)"
			(fresh '(clabE @ !! exeqd n @ aneq2d opCongP)))
		(theorem F stateArgMem ((bound r v set) (e set) (X class))
			#"e ec. state_arg X <-> E. v E. r (zOp v r e /\ r ec. X)"
			(fresh '(clabE @ !! exeqd v @ !! exeqd r @ aneq1d opCongP)))
		(theorem F stateTailPut ((w n e set)) #"zEmpty n -> zOp w n e -> e ec. state_tail w"
			(fresh
				'(exp @ sylibr stateTailMem @ !! put m @ exp @ iand (mpbird (Lsyl emptyCong anl) anrl)
					(mpbird (Lsyl opCongB anl) anrr))))
		(theorem F stateArgPut ((v r e set) (X class)) #"r ec. X -> zOp v r e -> e ec. state_arg X"
			(fresh
				'(exp @ sylibr stateArgMem @ !! put a @ exp @ !! put b @ exp @ iand
					(mpbird (Lsyl opCongB anl) (mpbird (Lsyl opCongA anrl) (Lsyl anr anrr)))
					(mpbird (Lsyl clCong anl) (Lsyl anl anrr)))))
		(theorem F stateTailGet ((v r e w set)) #"e ec. state_tail w -> zOp v r e -> v =s w"
			(fresh '(sylbi stateTailMem @ !! eex n @ exp @ Lsyl anl @ sylc opInject anr anlr)))
		(theorem F stateArgGet ((v r e set) (X class)) #"e ec. state_arg X -> zOp v r e -> r ec. X"
			(fresh
				'(sylbi stateArgMem @ !! eex a @ !! eex b @ exp @ mpbid
					(Lsyl clCong @ Lsyl anr @ sylc opInject anll anr) anlr)))
		(theorem F statePer ((bound v e set) (P C (wff v e)) (G wff) (c set) (h #"C -> P -> G"))
			#"(E. v E. e zOp v e c /\ A. v A. e (zOp v e c -> C)) -> A. v A. e (zOp v e c -> P) -> G"
			'(exp @ sylc ex2E
				(sylc (!! al2imi v @ !! al2imi e @ exp @ exp @ sylc h (Lmpd anr anll) (Lmpd anr anlr))
					(Lsyl anr anl) anr) (Lsyl anl anl)))
		(theorem F stateAtRun
			((bound v e o set) (P (wff v e o)) (C (wff v e)) (b a q set) (W class)
				(h #"C -> P -> yJc o b -> b ec. W"))
			#"a ec. yCtr v e C -> yRun (yProg v e o P) a q -> yJc q b -> b ec. W"
			(fresh
				'(sylbi ctrMem @ Lcom12 @ !! eex t @ Lcom12 @ exp @ Lmpd anrl @ Lsyl
					(!! get o @ bi1d @ imeqd opCongB @ imeq1d yJcCongO) @ Lmpd (Lsyl progAll anrr) @ Lsyl
					(!! alimd o @ exp @ exp @ Lmpd (Lmpd anr anlr) @ Lsyl (statePer h) anll) anl)))
		# Lift a world-transfer proof on decoded blocks to a step on the actual encoded configurations
		(theorem F pub state_flow
			((bound v e o set) (P (wff v e o)) (C (wff v e)) (b a set) (W class)
				(h #"C -> P -> yJc o b -> b ec. W"))
			#"a ec. yCtr v e C -> yStep (yProg v e o P) a b -> b ec. W"
			(fresh '(Lcom12 @ !! eex q @ Lcom12 @ exp @ Lmpd anrr @ Lmpd anrl @ Lsyl (stateAtRun h) anl)))
		(theorem F stateTailNil ((v r e w set)) #"e ec. state_tail w -> zOp v r e -> zEmpty r"
			(fresh
				'(sylbi stateTailMem @ !! eex n @ exp @ mpbid
					(Lsyl emptyCong @ Lsyl anr @ sylc opInject anlr anr) anll)))
		(theorem F stateDecArg
			((bound v r set) (e set) (S X class) (K (wff v r)) (F wff) (h #"r ec. X -> K -> F"))
			#"e ec. state_arg X -> yDec e S v r K -> F"
			'(Lcom12 @ !! eex v @ !! eex r @ Lcom12 @ exp @ sylc h (sylc stateArgGet anl (Lsyl anl anrl)) anrr))
		(theorem F stateDecTail
			((bound v r set) (e w set) (S class) (K (wff v r)) (F wff) (h #"v =s w -> K -> F"))
			#"e ec. state_tail w -> yDec e S v r K -> F"
			'(Lcom12 @ !! eex v @ !! eex r @ Lcom12 @ exp @ sylc h (sylc stateTailGet anl (Lsyl anl anrl))
				anrr))
		(theorem F stateDecNotNil ((bound x s set) (r set) (T class) (K (wff x s)))
			#"yDec r T x s K -> ~ zEmpty r"
			'(!! eex x @ !! eex s @ Lsyl opNonEmpty anll))
		(theorem F stateShort ((bound v r x s set) (e w set) (S T class) (K (wff v r x s)) (F wff))
			#"e ec. state_tail w -> yDec e S v r (yDec r T x s K) -> F"
			'(Lcom12 @ !! eex v @ !! eex r @ Lcom12 @ exp @ sylc absurd (Lsyl stateDecNotNil anrr)
				(sylc stateTailNil anl (Lsyl anl anrl))))
		(theorem F stateMkArg
			((bound e set) (a r set) (X class) (K (wff e)) (F wff) (h #"e ec. state_arg X -> K -> F"))
			#"r ec. X -> yMk a r e K -> F"
			'(Lcom12 @ !! eex e @ Lcom12 @ exp @ sylc h (sylc stateArgPut anl anrl) anrr))
		(theorem F stateMkTail
			((bound n e set) (s w set) (K (wff n e)) (F wff) (h #"e ec. state_tail w -> K -> F"))
			#"s =s w -> yMk0 n (yMk s n e K) -> F"
			'(Lcom12 @ !! eex n @ Lcom12 @ exp @ Lmpd anrr @ Lsyl
				(Lcom12 @ !! eex e @ exp @ sylc h (sylc stateTailPut anrr (mpbid (Lsyl opCongA anrl) anll))
					anlr) (iand anl anrl)))
		(theorem F stateNoJump ((o b set) (F wff)) #"yU o -> yJc o b -> F"
			'(Lcom12 @ Lsyl absurd yJcNotU))
		(theorem F stateRes ((bound x set) (o b set) (G H F wff) (R K (wff x)) (h #"H -> K -> yJc o b -> F"))
			#"H -> yRes o G x R K -> yJc o b -> F"
			'(Lcom12 @ eori (Lsyl (!! eex x @ Lsyl (Lcom12 h) anr) anr) (Lsyl (Lcom12 @ La1i stateNoJump) anr)))
		(theorem F stateBr
			((V class) (o c b set) (H K L F wff) (h #"H -> K -> yJc o b -> F") (i #"H -> L -> yJc o b -> F"))
			#"H -> yBr V o c K L -> yJc o b -> F"
			'(Lcom12 @ eori (eori (Lsyl (Lcom12 h) anr) (Lsyl (Lcom12 i) anr))
				(Lsyl (Lcom12 @ La1i stateNoJump) anr)))
		(theorem F stateDecWitness
			((bound v r set) (e set) (S class) (K (wff v r)) (F wff) (h #"zOp v r e -> K -> F"))
			#"yDecA e S v r K -> F"
			'(sylc ex2E (Lsyl (!! alimi v @ !! alimi r @ exp @ sylc h anrl (Lmpd anrr @ Lmpd anrl anl)) anr)
				anl))
		(theorem F stateTailWitness ((bound v r w set) (e set) (S class) (K (wff v r)))
			#"yDecA e S v r (yNilA r K) -> E. w e ec. state_tail w"
			'(stateDecWitness @ exp @ !! put w @ exp @ sylc stateTailPut (Lsyl anl anrr)
				(mpbird (Lsyl opCongA anl) anrl)))
		(theorem F stateArgWitness
			((bound v r w set) (e set) (S class) (X (class w)) (K (wff v r)) (h #"K -> E. w r ec. X"))
			#"yDecA e S v r K -> E. w e ec. state_arg X"
			'(stateDecWitness @ Lcom12 @ Lsyl (Lcom12 @ !! eximd w @ Lcom12 stateArgPut) h))
		(theorem F stateCtrWitness ((bound v e set) (c set) (C (wff v e)) (F wff) (h #"zOp v e c -> C -> F"))
			#"c ec. yCtr v e C -> F"
			'(sylbi ctrMem @ sylc ex2E (Lsyl (!! alimi v @ !! alimi e @ exp @ sylc h anr (Lmpd anr anl)) anr)
				anl))
		# Link two formula-dispatched blocks; each transfers the current-world frame independently
		(theorem F pub state_link
			((bound v e o q c a b x z set) (B1 B2 (wff v e o)) (I (wff v e)) (D1 D2 D C1 C2 T1 T2 W class)
				(h1 #"yChecksL (yProg v e o B1) D1 (yProg v e o (B1 \/ B2)) D C1 T1")
				(h2 #"yChecksL (yProg v e o B2) D2 (yProg v e o (B1 \/ B2)) D C2 T2")
				(a1 #"c ec. C1 -> yRun (yProg v e o (B1 \/ B2)) c q -> yRun (yProg v e o B1) c q")
				(a2 #"c ec. C2 -> yRun (yProg v e o (B1 \/ B2)) c q -> yRun (yProg v e o B2) c q")
				(b1 #"yHas D1 c -> yRun (yProg v e o B1) c q -> yRun (yProg v e o (B1 \/ B2)) c q")
				(b2 #"yHas D2 c -> yRun (yProg v e o B2) c q -> yRun (yProg v e o (B1 \/ B2)) c q")
				(d1 #"yHas D1 c -> yHas D c") (d2 #"yHas D2 c -> yHas D c")
				(t1 #"x ec. T1 -> x ec. C1 \/ x ec. C2") (t2 #"x ec. T2 -> x ec. C1 \/ x ec. C2")
				(frame #"a ec. W -> a ec. yCtr v e I") (f1 #"I -> B1 -> yJc o b -> b ec. W")
				(f2 #"I -> B2 -> yJc o b -> b ec. W"))
			#"state_safe (yProg v e o (B1 \/ B2)) D {z | z ec. C1 \/ z ec. C2} W"
			(fresh
				'(stateLinkClosed h1 h2 a1 a2 b1 b2 d1 d2 t1 t2
					(Lsyl (state_flow @ Lcom12 @ eori (Lcom12 f1) (Lcom12 f2)) frame))))))
