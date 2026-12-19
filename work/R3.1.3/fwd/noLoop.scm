# Copied from R3.4b/noLoop.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd noLoop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd r34t) F) R3.1.3/fwd/r34t:)
		(prefix (only (R3.1.3 fwd det) F) R3.1.3/fwd/det:))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/noLoop"))
		(import-unit F R3.1.3/fwd/r34t:F)
		(import-unit F R3.1.3/fwd/det:F)
		# From rip `p` and bank `r`, every run of image `Y` on the byte machine stays silent. In its first 256 steps a state
		# steps on, or is a `ud2` where a failed `mmap` faults; else it is within `n` steps, steps on before step `n`, and at
		# step `n` is at the Linux `exit` call with status `bit`; some silent run makes that call. So no run diverges, emits
		# an event or gets stuck elsewhere. `Y` is a set, so that a run exists at all
		(def F r34b_must ((Y class) (p r bit set) (dummy y n tr j w q s m w2 o set)) wff
			#"E. y y = Y /\ E. n ((pNat n /\ E. tr E. w ((zEmpty tr /\ p4c_reach Y p r tr n w) /\ E. q E. s E. m (a64_cfg q s m tr w /\ x_exitStep m q s bit))) /\ A. tr A. j A. w (pNat j -> p4c_reach Y p r tr j w -> E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) \/ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step)))))))")

		(theorem F r34b_edge ((w w2 set) (bound o set))
			#"E. o (zOp w w2 o /\ o e. p4c_step) <-> iterEdge w w2 p4c_step"
			'(!! exeqi o (aneq2i bElCv)))
		(theorem F pub r34b_exitHalts ((q s m t w bit set) (bound w2 o set))
			#"a64_cfg q s m t w -> x_exitStep m q s bit -> ~ E. w2 E. o (zOp w w2 o /\ o e. p4c_step)"
			(proof
				(stuck #"a64_cfg q s m t w /\ x_exitStep m q s bit -> ~ iterEdge w w2 p4c_step" nl_stuck)
				(exp (!! nexd w2 (Lsyl (con3 (bi1i r34b_edge)) stuck)))))

		# What `r34b_must` says of every state reached in `j` steps, with its step `n` given
		(def F local r34b_due ((Y class) (p r bit n set) (dummy tr j w q s m w2 o set)) wff
			#"A. tr A. j A. w (pNat j -> p4c_reach Y p r tr j w -> (~ paLT n j /\ E. q E. s E. m (a64_cfg q s m tr w /\ ((j = n -> x_exitStep m q s bit) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))))")
		(theorem F r34b_mustDue ((Y class) (p r bit set) (bound y n set))
			#"r34b_must Y p r bit -> E. y y = Y /\ E. n (pNat n /\ r34b_due Y p r bit n)" 'Lid)
		(theorem F r34b_dueAt ((Y class) (p r bit n set) (bound tr j w q s m w2 o set))
			#"r34b_due Y p r bit n /\ pNat j /\ p4c_reach Y p r tr j w -> ~ paLT n j /\ E. q E. s E. m (a64_cfg q s m tr w /\ ((j = n -> x_exitStep m q s bit) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))"
			'(imp @ imp @ Lsyl eal @ Lsyl eal eal))
		(theorem F r34b_dueStay ((Y class) (p r bit n set) (bound tr j w set))
			#"r34b_due Y p r bit n /\ pNat j /\ p4c_reach Y p r tr j w -> ~ paLT n j"
			'(Lsyl anl (!! r34b_dueAt _ _ _ aux1 aux2 aux3 aux4 aux5)))
		(theorem F r34b_dueNext ((Y class) (p r bit n set) (bound tr j w w2 set))
			#"r34b_due Y p r bit n /\ pNat j /\ p4c_reach Y p r tr j w -> paLT j n -> E. w2 iterEdge w w2 p4c_step"
			'(Lsyl (!! eex aux1 @ !! eex aux2 @ !! eex aux3 @ syl6 (!! eximi w2 (bi1i (!! r34b_edge aux4))) (Lsyl anr anr)) (Lsyl anr r34b_dueAt)))
		(theorem F r34b_dueExit ((Y class) (p r bit n set) (bound tr j w q s m set))
			#"r34b_due Y p r bit n /\ pNat j /\ p4c_reach Y p r tr j w -> j = n -> E. q E. s E. m (a64_cfg q s m tr w /\ x_exitStep m q s bit)"
			'(exp @ Lmpd (Lsyl (Lsyl anr (!! r34b_dueAt _ _ _ _ _ _ aux1 aux2)) anl) @ !! eximd q @ !! eximd s @ !! eximd m @ exp @ iand
				(Lsyl anl anr) (Lmpd (Lsyl anr anl) (Lsyl anl (Lsyl anr anr)))))

		# Some run takes `J` steps, as long as step `n` is not behind
		(def F local r34b_runs ((Y class) (p r tr n set) (J class) (dummy j w set)) wff
			#"~ paLT n J -> E. j E. w (j = J /\ p4c_reach Y p r tr j w)")
		(theorem F r34b_runsCong ((Y class) (p r tr n set) (A B class))
			#"A = B -> (r34b_runs Y p r tr n A <-> r34b_runs Y p r tr n B)"
			'(imeqd (noteqd ordLtCongR) (!! exeqd aux1 @ !! exeqd aux2 @ aneq1d Teqeq2)))
		(theorem F r34b_runs0 ((Y class) (p r tr n set) (bound y c e set)) #"E. y y = Y -> r34b_runs Y p r tr n mz"
			(proof
				(start #"y = Y /\ a64_cfg p r y tr c /\ zEmpty e -> r34b_runs Y p r tr n mz"
					(a1d @ Lsyl (!! iex e) @ Lsyl (!! iex c) @ iand (Lsyl mZeroBridge anr) (imp (imp p4f_reach0))))
				(!! eex y @ !! opsUse c (La1i bk_cfgExists) @ !! opsUse e (La1i emptySet) start)))
		(theorem F r34b_runsS ((Y class) (p r bit n y set) (bound tr j w w2 k set))
			#"r34b_due Y p r bit n /\ pNat n /\ pNat y -> r34b_runs Y p r tr n y -> r34b_runs Y p r tr n (ms y)"
			(proof
				(room #"pNat n /\ pNat y /\ ~ paLT n (ms y) -> paLT y n" (bkM_nlt anll (Lsyl pSuccNat anlr) anr))
				(behind #"pNat n /\ pNat y /\ ~ paLT n (ms y) -> ~ paLT n y" (sylc xs_asym anlr room))
				(next #"r34b_due Y p r bit n /\ pNat y /\ paLT y n /\ (j = y /\ p4c_reach Y p r tr j w) -> E. w2 iterEdge w w2 p4c_step"
					(sylc r34b_dueNext
						(iand (iand an3l (mpbird (Lsyl bNatCong anrl) anllr)) anrr)
						(mpbird (Lsyl word_ltCongL anrl) anlr)))
				(longer #"j = y /\ p4c_reach Y p r tr j w /\ zSucc j k /\ iterEdge w w2 p4c_step -> k = ms y /\ p4c_reach Y p r tr k w2"
					(iand (mEqTrd (Lsyl mSuccBridge anlr) (Lsyl Tsuceq an3l)) (Lmpd anr (Lmpd anlr (Lsyl p4f_snoc anllr)))))
				(step #"r34b_due Y p r bit n /\ pNat y /\ paLT y n /\ (j = y /\ p4c_reach Y p r tr j w) -> E. k E. w2 (k = ms y /\ p4c_reach Y p r tr k w2)"
					(Lmpd (La1i successorExists) @ !! eximd k @ exp @ Lmpd (anwl next) @ !! eximd w2 @ exp @ Lsyl longer @ iand
						(iand (Lsyl anr anll) anlr) anr))
				(side #"r34b_due Y p r bit n /\ pNat n /\ pNat y /\ r34b_runs Y p r tr n y /\ ~ paLT n (ms y) -> pNat n /\ pNat y /\ ~ paLT n (ms y)"
					(iand (Lsyl (iand anlr anr) anll) anr))
				(before #"r34b_due Y p r bit n /\ pNat n /\ pNat y /\ r34b_runs Y p r tr n y /\ ~ paLT n (ms y) -> E. j E. w (j = y /\ p4c_reach Y p r tr j w)"
					(Lmpd (Lsyl behind side) anlr))
				(exp @ exp @ Lmpd before @ !! opsElim j @ !! opsElim w @ exp @ Lsyl step @ iand
					(anwl (iand (Lsyl (iand anll anr) anll) (Lsyl room side))) anr)))
		(theorem F r34b_runsAll ((Y class) (p r bit n set) (bound tr y set))
			#"E. y y = Y /\ (pNat n /\ r34b_due Y p r bit n) -> pNat n -> r34b_runs Y p r tr n n"
			'(!! interpIndD aux1 aux4 r34b_runsCong r34b_runsCong r34b_runsCong r34b_runsCong (Lsyl (!! r34b_runs0 _ aux2 aux3) anl)
				(Lsyl (!! r34b_runsS _ aux5 aux6 aux7 aux8) (iand (iand (Lsyl anrr anl) (Lsyl anrl anl)) anr))))
		# So some run takes `n` steps, and is at the `exit` call then
		(theorem F r34b_lastRun ((Y class) (p r bit n set) (bound tr j w y set))
			#"E. y y = Y /\ (pNat n /\ r34b_due Y p r bit n) -> E. j E. w (j = n /\ p4c_reach Y p r tr j w)"
			'(Lmpd (Lsyl ordIrrefl anrl) (Lmpd anrl r34b_runsAll)))
		(theorem F r34b_lastExit ((Y class) (p r bit n set) (bound tr j w q s m set))
			#"pNat n /\ r34b_due Y p r bit n /\ (j = n /\ p4c_reach Y p r tr j w) -> E. q E. s E. m (a64_cfg q s m tr w /\ x_exitStep m q s bit)"
			'(sylc r34b_dueExit (iand (iand anlr (mpbird (Lsyl bNatCong anrl) anll)) anrr) anrl))
		(theorem F r34b_noTrace ((q s m tr w set) (bound t set))
			#"a64_cfg q s m tr w /\ zEmpty tr -> E. t (a64_cfg q s m t w /\ zEmpty t)"
			'(!! put t @ exp @ iand (mpbird (Lsyl bkM_cfgT anl) anrl) (mpbird (Lsyl emptyCong anl) anrr)))
		(theorem F r34b_silentExit ((Y class) (p r bit set) (bound tr j w q s m set))
			#"zEmpty tr /\ p4c_reach Y p r tr j w /\ (a64_cfg q s m tr w /\ x_exitStep m q s bit) -> p4t_nativeExit Y p r bit"
			'(Lsyl iex @ iand anll @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @
				Lmpd (Lsyl r34b_noTrace (iand anrl anll)) @ !! eximd aux1 @ exp @ iand
				(iand (Lsyl anlr anl) anr) (Lsyl anrr anl)))
		(theorem F pub r34b_mustRun ((Y class) (p r bit set)) #"r34b_must Y p r bit -> p4t_nativeExit Y p r bit"
			(proof
				(split #"r34b_must Y p r bit -> E. y y = Y /\ E. n (pNat n /\ r34b_due Y p r bit n)" r34b_mustDue)
				(one #"E. y y = Y /\ (pNat n /\ r34b_due Y p r bit n) -> p4t_nativeExit Y p r bit"
					(!! opsUse tr (La1i emptySet) @ Lmpd (Lsyl r34b_lastRun anl) @ !! opsElim j @ !! opsElim w @ exp @
						Lmpd (Lsyl r34b_lastExit (iand (Lsyl anr anll) anr)) @ !! opsElim q @ !! opsElim s @ !! opsElim m @
						exp @ Lsyl r34b_silentExit (iand (iand (Lsyl anlr anl) (Lsyl anrr anl)) anr)))
				(!! opsUse n (Lsyl anr split) (Lsyl one (iand (Lsyl anl (Lsyl split anl)) anr)))))

		# Two such steps `n` are equal, and one state has one status
		(theorem F r34b_exitOne ((q s m q2 s2 m2 t w b1 b2 set))
			#"(a64_cfg q s m t w /\ x_exitStep m q s b1) /\ (a64_cfg q2 s2 m2 t w /\ x_exitStep m2 q2 s2 b2) -> b1 = b2"
			(proof
				(bank #"(a64_cfg q s m t w /\ x_exitStep m q s b1) /\ (a64_cfg q2 s2 m2 t w /\ x_exitStep m2 q2 s2 b2) -> s = s2"
					(Lsyl anrl (sylc bkM_cfgInj anll anrl)))
				(status #"x_exitStep m q s b1 -> x_reg s x_rdi = b1" anrl)
				(status2 #"x_exitStep m2 q2 s2 b2 -> x_reg s2 x_rdi = b2" anrl)
				(mEqTrd (opsSym (Lsyl status anlr)) (mEqTrd (bkM_regD bank) (Lsyl status2 anrr)))))
		(theorem F r34b_notBefore ((Y class) (p r bit n i set) (bound tr j w set))
			#"pNat i /\ r34b_due Y p r bit n /\ (j = i /\ p4c_reach Y p r tr j w) -> ~ paLT n i"
			'(mpbid (noteqd (Lsyl ordLtCongR anrl))
				(Lsyl r34b_dueStay (iand (iand anlr (mpbird (Lsyl bNatCong anrl) anll)) anrr))))
		(theorem F r34b_notShorter ((Y class) (p r b1 b2 n1 n2 set) (bound y set))
			#"E. y y = Y /\ (pNat n1 /\ r34b_due Y p r b1 n1) /\ r34b_due Y p r b2 n2 -> ~ paLT n2 n1"
			'(Lmpd (Lsyl (!! r34b_lastRun aux1) anl) @ !! opsElim aux2 @ !! opsElim aux3 @ exp @ Lsyl r34b_notBefore @ iand
				(iand (Lsyl anrl anll) anlr) anr))
		(theorem F pub r34b_mustBit ((Y class) (p r b1 b2 set)) #"r34b_must Y p r b1 -> r34b_must Y p r b2 -> b1 = b2"
			(proof
				(split1 #"r34b_must Y p r b1 -> E. y y = Y /\ E. n1 (pNat n1 /\ r34b_due Y p r b1 n1)" r34b_mustDue)
				(split2 #"r34b_must Y p r b2 -> E. y y = Y /\ E. n2 (pNat n2 /\ r34b_due Y p r b2 n2)" r34b_mustDue)
				(not21 #"E. y y = Y /\ (pNat n1 /\ r34b_due Y p r b1 n1) /\ (pNat n2 /\ r34b_due Y p r b2 n2) -> ~ paLT n2 n1"
					(Lsyl r34b_notShorter (iand anl anrr)))
				(not12 #"E. y y = Y /\ (pNat n1 /\ r34b_due Y p r b1 n1) /\ (pNat n2 /\ r34b_due Y p r b2 n2) -> ~ paLT n1 n2"
					(Lsyl r34b_notShorter (iand (iand anll anr) (Lsyl anrr anl))))
				(equal #"E. y y = Y /\ (pNat n1 /\ r34b_due Y p r b1 n1) /\ (pNat n2 /\ r34b_due Y p r b2 n2) -> n1 = n2"
					(Lmpd (sylc xi_tri anrl (Lsyl anrl anl))
						(eord (eord idd (Lsyl absurd not12)) (Lsyl absurd not21))))
				(last #"E. y y = Y /\ (pNat n1 /\ r34b_due Y p r b1 n1) /\ (pNat n2 /\ r34b_due Y p r b2 n2) /\ (j = n1 /\ p4c_reach Y p r tr j w) -> b1 = b2"
					(Lmpd (Lsyl r34b_lastExit (iand (Lsyl anr anll) anr)) @ !! opsElim q @ !! opsElim s @ !! opsElim m @ exp @
						Lmpd (Lsyl r34b_lastExit (anwl (iand anlr (iand (mEqTrd anrl (Lsyl equal anl)) anrr)))) @
						!! opsElim q2 @ !! opsElim s2 @ !! opsElim m2 @ exp @ Lsyl r34b_exitOne (iand anlr anr)))
				(one #"E. y y = Y /\ (pNat n1 /\ r34b_due Y p r b1 n1) /\ (pNat n2 /\ r34b_due Y p r b2 n2) -> b1 = b2"
					(Lmpd (Lsyl r34b_lastRun anl) @ !! opsElim j @ !! opsElim w (exp last)))
				(exp @ !! opsUse n1 (Lsyl anr (Lsyl split1 anl)) @ !! opsUse n2 (Lsyl anr (Lsyl split2 anlr)) @ Lsyl one @
					iand (iand (Lsyl anl (Lsyl split1 an3l)) anlr) anr)))
		(theorem F r34b_reachNat ((Y class) (p r tr j w set)) #"p4c_reach Y p r tr j w -> pNat j"
			'(!! eex aux1 @ !! eex aux2 @ Lsyl (Lsyl indNatCv xi_foldFin) anr))
		(theorem F pub r34b_mustEvery ((Y class) (p r bit b2 set) (bound tr set))
			#"r34b_must Y p r bit -> p4c_run Y p r tr b2 -> zEmpty tr /\ bit = b2"
			(proof
				(reach #"r34b_due Y p r bit n /\ pNat n /\ ((p4c_reach Y p r tr j w /\ (a64_cfg q s m t w /\ zEmpty t)) /\ x_exitStep m q s b2) -> p4c_reach Y p r tr j w"
					(Lsyl anll anr))
				(at #"r34b_due Y p r bit n /\ pNat n /\ ((p4c_reach Y p r tr j w /\ (a64_cfg q s m t w /\ zEmpty t)) /\ x_exitStep m q s b2) -> r34b_due Y p r bit n /\ pNat j /\ p4c_reach Y p r tr j w"
					(iand (iand anll (Lsyl r34b_reachNat reach)) reach))
				(halt #"r34b_due Y p r bit n /\ pNat n /\ ((p4c_reach Y p r tr j w /\ (a64_cfg q s m t w /\ zEmpty t)) /\ x_exitStep m q s b2) -> ~ E. w2 iterEdge w w2 p4c_step"
					(!! nexd w2 (Lsyl nl_stuck (iand (Lsyl anl (Lsyl anlr anr)) (Lsyl anr anr)))))
				(equal #"r34b_due Y p r bit n /\ pNat n /\ ((p4c_reach Y p r tr j w /\ (a64_cfg q s m t w /\ zEmpty t)) /\ x_exitStep m q s b2) -> j = n"
					(Lmpd (sylc xi_tri anlr (Lsyl r34b_reachNat reach)) @ eord
						(eord idd (Lsyl absurd (mtand halt (imp (Lsyl r34b_dueNext at))))) (Lsyl absurd (Lsyl r34b_dueStay at))))
				(same #"(a64_cfg q s m t w /\ zEmpty t) /\ x_exitStep m q s b2 /\ (a64_cfg q2 s2 m2 tr w /\ x_exitStep m2 q2 s2 bit) -> tr =s t"
					(Lsyl (bi1i mSetEq) (Lsyl anr (Lsyl anr (Lsyl anr (sylc bkM_cfgInj anrl (Lsyl anll anl)))))))
				(both #"(a64_cfg q s m t w /\ zEmpty t) /\ x_exitStep m q s b2 /\ (a64_cfg q2 s2 m2 tr w /\ x_exitStep m2 q2 s2 bit) -> zEmpty tr /\ bit = b2"
					(iand (mpbird (Lsyl emptyCong same) (Lsyl anlr anl))
						(Lsyl r34b_exitOne (iand anr (iand (mpbird (Lsyl bkM_cfgT same) (Lsyl anll anl)) anlr)))))
				(one #"r34b_due Y p r bit n /\ pNat n /\ ((p4c_reach Y p r tr j w /\ (a64_cfg q s m t w /\ zEmpty t)) /\ x_exitStep m q s b2) -> zEmpty tr /\ bit = b2"
					(Lmpd (Lmpd equal (Lsyl r34b_dueExit at)) @ !! opsElim q2 @ !! opsElim s2 @ !! opsElim m2 @ exp @
						Lsyl both (iand (anwl (iand (Lsyl anlr anr) (Lsyl anr anr))) anr)))
				(split #"r34b_must Y p r bit -> E. y y = Y /\ E. n (pNat n /\ r34b_due Y p r bit n)" r34b_mustDue)
				(!! opsUse n (Lsyl anr split) @ !! opsElim j @ !! opsElim w @ !! opsElim q @ !! opsElim s @ !! opsElim m @
					!! opsElim t @ exp @ Lsyl one (iand (anwl (iand (Lsyl anr anr) (Lsyl anl anr))) anr))))
		(theorem F pub r34b_mustBound ((Y class) (p r bit set) (bound n tr j w q s m w2 o set))
			#"r34b_must Y p r bit -> E. n (pNat n /\ A. tr A. j A. w (p4c_reach Y p r tr j w -> ~ paLT n j /\ (E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ x_ud2 m q) \/ x_exitStep m q s bit)) \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))"
			(proof
				(at #"r34b_due Y p r bit n /\ p4c_reach Y p r tr j w -> r34b_due Y p r bit n /\ pNat j /\ p4c_reach Y p r tr j w"
					(iand (iand anl (Lsyl r34b_reachNat anr)) anr))
				(next #"r34b_due Y p r bit n /\ p4c_reach Y p r tr j w -> paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step)"
					(syl6 (!! eximi w2 (bi2i r34b_edge)) (Lsyl r34b_dueNext at)))
				(split #"r34b_must Y p r bit -> E. y y = Y /\ E. n (pNat n /\ r34b_due Y p r bit n)" r34b_mustDue)
				(Lsyl (!! eximi n @ iand anl @ Lsyl (!! iald tr @ !! iald j @ !! iald w @ exp (iand (Lsyl r34b_dueStay at) next)) anr)
					(Lsyl anr split))))

		# A silent run to the `exit` call fixes every run: they go in lockstep, RFLAGS aside
		(def F local r34b_known ((Y class) (p r bit te n wn a m set)) wff
			#"nl_words r /\ zEmpty te /\ (((m = Y /\ a64_cfg p r m te a) /\ foldVal a p4c_step n wn) /\ nl_exits te wn bit)")
		(def F local r34b_other ((Y class) (p r tr j w b m set)) wff
			#"(m = Y /\ a64_cfg p r m tr b) /\ foldVal b p4c_step j w")
		(theorem F r34b_start ((Y class) (p r bit te n wn a m tr j w b k set))
			#"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k -> nl_cfgs te tr a b"
			(proof
				(memory #"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k -> m = k"
					(mEqTrd (Lsyl anll (Lsyl anrl anl)) (opsSym (Lsyl anll anr))))
				(Lsyl nl_cfgsSelf
					(iand (Lsyl anll anl)
						(iand (Lsyl anlr (Lsyl anrl anl))
							(mpbird (Lsyl nl_cfgD (iand (La1i mEqId) (iand (La1i mEqId) memory))) (Lsyl anlr anr)))))))
		(theorem F r34b_knownNat ((Y class) (p r bit te n wn a m set)) #"r34b_known Y p r bit te n wn a m -> pNat n"
			'(Lsyl (Lsyl indNatCv xi_foldFin) (Lsyl anlr anr)))
		(theorem F r34b_otherNat ((Y class) (p r tr j w b m set)) #"r34b_other Y p r tr j w b m -> pNat j"
			'(Lsyl (Lsyl indNatCv xi_foldFin) anr))
		(theorem F r34b_exitOf ((Y class) (p r bit te n wn a m tr j w b k v set))
			#"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ foldVal b p4c_step n v -> nl_exits tr v bit"
			'(Lsyl nl_exitLock @ iand (Lsyl anrr anll) @ Lmpd anr @ Lmpd (Lsyl anlr (Lsyl anr anll)) @ Lsyl nl_lockGet @ iand
				(Lsyl anlr anll) (Lsyl r34b_start anl)))
		(theorem F r34b_notAfter ((Y class) (p r bit te n wn a m tr j w b k set))
			#"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k -> ~ paLT n j"
			'(casesd
				(exp @ Lmpd (Lmpd anr @ Lmpd (Lsyl anr anlr) @ Lsyl nl_cutGet (Lsyl r34b_knownNat anll)) @ !! opsElim v @
					!! opsElim u @ exp @ sylc absurd (Lsyl nl_exitStuck (Lsyl r34b_exitOf (iand anll anrl))) anrr)
				(exp anr)))
		(theorem F r34b_atEnd ((Y class) (p r bit te n wn a m tr j w b k set) (bound q s x w2 o set))
			#"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ j = n -> E. q E. s E. x (a64_cfg q s x tr w /\ ((j = n -> x_exitStep x q s bit) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))"
			(proof
				(exits #"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ j = n -> E. q E. s E. x (a64_cfg q s x tr w /\ x_exitStep x q s bit)"
					(Lsyl r34b_exitOf (iand anl (mpbid (Lsyl foldL (Lsyl (bi1i mSetEq) anr)) (Lsyl anr anlr)))))
				(level #"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ j = n -> ~ paLT j n"
					(mpbird (noteqd (Lsyl word_ltCongL anr)) (Lsyl ordIrrefl (Lsyl r34b_knownNat anll))))
				(Lmpd exits @ !! eximd q @ !! eximd s @ !! eximd x @ exp @ iand anrl @ iand (a1d anrr) (Lsyl absurd (anwl level)))))
		(theorem F r34b_beforeEnd ((Y class) (p r bit te n wn a m tr j w b k set) (bound q s x w2 o v u set))
			#"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ paLT j n -> E. q E. s E. x (a64_cfg q s x tr w /\ ((j = n -> x_exitStep x q s bit) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))"
			(proof
				(known #"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ paLT j n -> E. v E. u (foldVal a p4c_step j v /\ iterEdge v u p4c_step)"
					(Lmpd anr @ Lmpd (Lsyl anlr (Lsyl anr anll)) @ Lsyl nl_cutGet (Lsyl r34b_otherNat anlr)))
				(tied #"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ foldVal a p4c_step j v -> nl_cfgs te tr v w"
					(Lmpd (Lsyl anr anlr) @ Lmpd anr @ Lsyl nl_lockGet @ iand (Lsyl anlr anll) (Lsyl r34b_start anl)))
				(next #"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ (foldVal a p4c_step j v /\ iterEdge v u p4c_step) -> E. w2 iterEdge w w2 p4c_step"
					(Lmpd (Lsyl tied (iand anl anrl)) (Lsyl nl_goLock (iand (Lsyl anlr anll) anrr))))
				(edge #"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ (foldVal a p4c_step j v /\ iterEdge v u p4c_step) -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step)"
					(Lsyl (!! eximi w2 (bi2i r34b_edge)) next))
				(place #"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ (foldVal a p4c_step j v /\ iterEdge v u p4c_step) -> E. q E. s E. x a64_cfg q s x tr w"
					(Lsyl nl_cfgsAt (Lsyl tied (iand anl anrl))))
				(early #"r34b_known Y p r bit te n wn a m /\ r34b_other Y p r tr j w b k /\ paLT j n -> ~ j = n"
					(mtand (Lsyl ordIrrefl (Lsyl r34b_knownNat anll)) (mpbid (Lsyl word_ltCongL anr) anlr)))
				(Lmpd known @ !! opsElim v @ !! opsElim u @ exp @ Lmpd (Lsyl place (iand anll anr)) @ !! eximd q @ !! eximd s @
					!! eximd x @ exp @ iand anr @ iand (Lsyl absurd (anwll early)) (a1d (Lsyl edge (iand (anwl anll) anlr))))))
		(theorem F r34b_knownDue ((Y class) (p r bit te n wn a m set)) #"r34b_known Y p r bit te n wn a m -> r34b_due Y p r bit n"
			'(!! iald aux8 @ !! iald aux9 @ !! iald aux10 @ a1d @ !! opsElim aux12 @ !! opsElim aux11 @ exp @ iand r34b_notAfter @
				Lmpd (sylc xi_tri (Lsyl r34b_knownNat anl) (Lsyl r34b_otherNat anr)) @ eord
				(eord (exp r34b_atEnd) (exp (!! r34b_beforeEnd aux1 aux2 aux3 aux4 aux5 aux6 aux7))) (Lsyl absurd r34b_notAfter)))
		(theorem F r34b_runKnown ((Y class) (p r bit te n w t a k set) (bound q s m set))
			#"nl_words r /\ zEmpty te /\ ((a64_cfg q s m t w /\ zEmpty t) /\ x_exitStep m q s bit) /\ ((k = Y /\ a64_cfg p r k te a) /\ foldVal a p4c_step n w) -> r34b_known Y p r bit te n w a k"
			(proof
				(noTrace #"zEmpty te /\ zEmpty t -> t = te" (mEqTrd (Lsyl mZeroBridge anr) (opsSym (Lsyl mZeroBridge anl))))
				(exits #"zEmpty te /\ ((a64_cfg q s m t w /\ zEmpty t) /\ x_exitStep m q s bit) -> nl_exits te w bit"
					(Lsyl (!! iex q) @ Lsyl (!! iex s) @ Lsyl (!! iex m) @ iand
						(mpbid (Lsyl bkM_cfgT (Lsyl (bi1i mSetEq) (Lsyl noTrace (iand anl (Lsyl anlr anr))))) (Lsyl anll anr))
						(Lsyl anr anr)))
				(iand anll (iand anr (Lsyl exits (iand anllr anlr))))))
		(theorem F r34b_knownMust ((Y class) (p r bit te w a set) (bound n k set))
			#"r34b_known Y p r bit te n w a k -> r34b_must Y p r bit"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) '(iand (Lsyl (!! iex k) (Lsyl anll anrl)) (Lsyl (!! iex n) (iand r34b_knownNat r34b_knownDue)))))
		(theorem F r34b_fromRun ((Y class) (p r bit set))
			#"nl_words r -> p4t_nativeExit Y p r bit -> r34b_must Y p r bit"
			(proof
				(one #"nl_words r /\ zEmpty te /\ ((p4c_reach Y p r te n w /\ (a64_cfg q s m t w /\ zEmpty t)) /\ x_exitStep m q s bit) -> r34b_must Y p r bit"
					(Lmpd (Lsyl anll anr) @ !! opsElim k @ !! opsElim a @ exp @ Lsyl r34b_knownMust @ Lsyl r34b_runKnown @ iand
						(iand anll (iand (Lsyl anr (Lsyl anl anlr)) (Lsyl anr anlr))) anr))
				(!! opsElim te @ exp @ Lmpd (Lsyl anr anr) @ !! opsElim n @ !! opsElim w @ !! opsElim q @ !! opsElim s @
					!! opsElim m @ !! opsElim t @ exp @ Lsyl one (iand (anwl (iand anl (Lsyl anl anr))) anr))))
		(theorem F pub r34b_mustIff ((M Args B K class) (p r bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> (r34b_srcExit M B Args bit <-> r34b_must (r34b_y M Args B K) p r bit)"
			(proof
				(native #"r34b_input M Args B K /\ r34b_cap M B K /\ a64_start (r34b_y M Args B K) p /\ x_state (r34b_y M Args B K) p r -> (r34b_srcExit M B Args bit <-> p4t_nativeExit (r34b_y M Args B K) p r bit)"
					(imp @ imp @ imp r34b_terminates))
				(exp @ exp @ exp @ ibid (exp (Lmpd (mpbid (anwl native) anr) (Lsyl r34b_fromRun (Lsyl anr anlr)))) (syl5 r34b_mustRun (bi2d native)))))
		(theorem F pub r34b_noNewLoop ((M Args B K class) (p r bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> r34b_srcExit M B Args bit -> r34b_must (r34b_y M Args B K) p r bit"
			'(exp @ exp @ exp @ bi1d (imp @ imp @ imp r34b_mustIff)))
		(theorem F pub r34b_noNewLoopE ((M Args B K class) (p r set) (bound bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> E. bit r34b_srcExit M B Args bit -> E. bit r34b_must (r34b_y M Args B K) p r bit"
			'(exp @ exp @ exp @ eximd @ imp @ imp @ imp r34b_noNewLoop))))
