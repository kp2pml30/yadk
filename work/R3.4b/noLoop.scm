(define-library (R3.4b noLoop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b r34bTerm) F) R3.4b/r34bTerm:)
		(only (R3.2.3 a64 sem) bkM-ne))
	(export F)
	(begin
		(define F (unit "R3.4b/noLoop"))
		(import-unit F R3.4b/r34bTerm:F)
		# From rip `p` and bank `r`, every run of image `Y` stays silent, does not stop before step `n`, takes no more than `n`
		# steps, and at step `n` is at the Linux `exit` call with status `bit`. So no run diverges, emits an event or gets stuck.
		# `Y` is a set, so that a run exists at all
		(def F r34b_must ((Y class) (p r bit set) (dummy y n tr j w q s m w2 o set)) wff
			#"E. y y = Y /\ E. n (pNat n /\ A. tr A. j A. w (pNat j -> a64_reach Y p r tr j w -> (~ paLT n j /\ E. q E. s E. m (a64_cfg q s m tr w /\ ((j = n -> x_exitStep m q s bit) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. a64_step)))))))")

		# The `exit` call has no successor: `0F` is no silent instruction, and a write needs rax = 1
		(theorem F r34b_sysAt ((M P class)) #"x_sysPrefix M P -> a64_at M P mz x_escape"
			(proof
				(fetched #"x_sysPrefix M P -> x_fetch M P" (Lsyl anl anl))
				(zero #"x_sysPrefix M P -> pAdd P mz = P" (Dadd02 (Lsyl ripNat (Lsyl anll fetched))))
				(octet #"x_sysPrefix M P -> x_byte M (pAdd P mz) = x_escape" (mEqTrd (Lsyl x_byteCong zero) (Lsyl anl anr)))
				(iand (mpbird (bkM_fetchD (La1i mEqId) zero) fetched) octet)))
		(theorem F r34b_sysIns ((M P R N S M2 class)) #"x_sysPrefix M P -> ~ a64_ins M P R N S M2"
			'(Lsyl bkM_tEsc r34b_sysAt))
		(theorem F r34b_exitNr () #"~ x_exitNr = u1" (bkM-ne 60 1))
		(theorem F r34b_exitEmit ((M P R N S B Z D class) (e set))
			#"x_reg R x_rax = x_exitNr -> ~ x_emitStep M P R N S B Z D e"
			'(Lsyl (con3 bkM_emitRax) (mpbird (noteqd (Teqeq1d Lid)) (La1i r34b_exitNr))))
		(theorem F r34b_exitOut ((M P R class) (bit tr w set))
			#"x_exitStep M P R bit -> ~ bkM_out M P R tr w"
			(fresh '(nexd @ nexd @ nexd @ Lsyl (con3 anr) (Lsyl r34b_sysIns anll))))
		(theorem F r34b_exitEm ((M P R class) (bit set))
			#"x_exitStep M P R bit -> ~ bkM_em M P R"
			(fresh '(nexd @ nexd @ nexd @ nexd @ nexd @ nexd @ Lsyl r34b_exitEmit (Lsyl anr anl))))
		(theorem F r34b_edge ((w w2 set) (bound o set))
			#"E. o (zOp w w2 o /\ o e. a64_step) <-> iterEdge w w2 a64_step"
			'(!! exeqi o (aneq2i bElCv)))
		(theorem F pub r34b_exitHalts ((q s m t w bit set) (bound w2 o set))
			#"a64_cfg q s m t w -> x_exitStep m q s bit -> ~ E. w2 E. o (zOp w w2 o /\ o e. a64_step)"
			(proof
				(neither #"x_exitStep m q s bit -> ~ (bkM_out m q s t w2 \/ bkM_em m q s)"
					(Lsyl (bi2i notor) (iand r34b_exitOut r34b_exitEm)))
				(stuck #"a64_cfg q s m t w /\ x_exitStep m q s bit -> ~ iterEdge w w2 a64_step"
					(mtand (Lsyl neither anr) (sylc bkM_steps anll anr)))
				(exp (!! nexd w2 (Lsyl (con3 (bi1i r34b_edge)) stuck)))))

		# What `r34b_must` says of every state reached in `j` steps, with its step `n` given
		(def F local r34b_due ((Y class) (p r bit n set) (dummy tr j w q s m w2 o set)) wff
			#"A. tr A. j A. w (pNat j -> a64_reach Y p r tr j w -> (~ paLT n j /\ E. q E. s E. m (a64_cfg q s m tr w /\ ((j = n -> x_exitStep m q s bit) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. a64_step))))))")
		(theorem F r34b_mustDue ((Y class) (p r bit set) (bound y n set))
			#"r34b_must Y p r bit -> E. y y = Y /\ E. n (pNat n /\ r34b_due Y p r bit n)" (fresh 'Lid))
		(theorem F r34b_dueAt ((Y class) (p r bit n set) (bound tr j w q s m w2 o set))
			#"r34b_due Y p r bit n /\ pNat j /\ a64_reach Y p r tr j w -> ~ paLT n j /\ E. q E. s E. m (a64_cfg q s m tr w /\ ((j = n -> x_exitStep m q s bit) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. a64_step))))"
			'(imp @ imp @ Lsyl eal @ Lsyl eal eal))
		(theorem F r34b_dueStay ((Y class) (p r bit n set) (bound tr j w set))
			#"r34b_due Y p r bit n /\ pNat j /\ a64_reach Y p r tr j w -> ~ paLT n j"
			(fresh '(Lsyl anl r34b_dueAt)))
		(theorem F r34b_dueNext ((Y class) (p r bit n set) (bound tr j w w2 set))
			#"r34b_due Y p r bit n /\ pNat j /\ a64_reach Y p r tr j w -> paLT j n -> E. w2 iterEdge w w2 a64_step"
			(fresh
				'(Lsyl (eex @ eex @ eex @ syl6 (!! eximi w2 (bi1i r34b_edge)) (Lsyl anr anr)) (Lsyl anr r34b_dueAt))))
		(theorem F r34b_dueExit ((Y class) (p r bit n set) (bound tr j w q s m set))
			#"r34b_due Y p r bit n /\ pNat j /\ a64_reach Y p r tr j w -> j = n -> E. q E. s E. m (a64_cfg q s m tr w /\ x_exitStep m q s bit)"
			(fresh
				'(exp @ Lmpd (Lsyl (Lsyl anr r34b_dueAt) anl) @ !! eximd q @ !! eximd s @ !! eximd m @ exp @ iand
					(Lsyl anl anr) (Lmpd (Lsyl anr anl) (Lsyl anl (Lsyl anr anr))))))

		# Some run takes `J` steps, as long as step `n` is not behind
		(def F local r34b_runs ((Y class) (p r tr n set) (J class) (dummy j w set)) wff
			#"~ paLT n J -> E. j E. w (j = J /\ a64_reach Y p r tr j w)")
		(theorem F r34b_runsCong ((Y class) (p r tr n set) (A B class))
			#"A = B -> (r34b_runs Y p r tr n A <-> r34b_runs Y p r tr n B)"
			(fresh '(imeqd (noteqd ordLtCongR) (exeqd @ exeqd @ aneq1d Teqeq2))))
		(theorem F r34b_runs0 ((Y class) (p r tr n set) (bound y c e set)) #"E. y y = Y -> r34b_runs Y p r tr n mz"
			(proof
				(start #"y = Y /\ a64_cfg p r y tr c /\ zEmpty e -> r34b_runs Y p r tr n mz"
					(a1d @ Lsyl (!! iex e) @ Lsyl (!! iex c) @ iand (Lsyl mZeroBridge anr) (imp (imp a64f_reach0))))
				(!! eex y @ !! opsUse c (La1i bk_cfgExists) @ !! opsUse e (La1i emptySet) start)))
		(theorem F r34b_runsS ((Y class) (p r bit n y set) (bound tr j w w2 k set))
			#"r34b_due Y p r bit n /\ pNat n /\ pNat y -> r34b_runs Y p r tr n y -> r34b_runs Y p r tr n (ms y)"
			(proof
				(room #"pNat n /\ pNat y /\ ~ paLT n (ms y) -> paLT y n" (bkM_nlt anll (Lsyl pSuccNat anlr) anr))
				(behind #"pNat n /\ pNat y /\ ~ paLT n (ms y) -> ~ paLT n y" (sylc xs_asym anlr room))
				(next #"r34b_due Y p r bit n /\ pNat y /\ paLT y n /\ (j = y /\ a64_reach Y p r tr j w) -> E. w2 iterEdge w w2 a64_step"
					(sylc r34b_dueNext
						(iand (iand an3l (mpbird (Lsyl bNatCong anrl) anllr)) anrr)
						(mpbird (Lsyl word_ltCongL anrl) anlr)))
				(longer #"j = y /\ a64_reach Y p r tr j w /\ zSucc j k /\ iterEdge w w2 a64_step -> k = ms y /\ a64_reach Y p r tr k w2"
					(iand (mEqTrd (Lsyl mSuccBridge anlr) (Lsyl Tsuceq an3l)) (Lmpd anr (Lmpd anlr (Lsyl a64f_snoc anllr)))))
				(step #"r34b_due Y p r bit n /\ pNat y /\ paLT y n /\ (j = y /\ a64_reach Y p r tr j w) -> E. k E. w2 (k = ms y /\ a64_reach Y p r tr k w2)"
					(Lmpd (La1i successorExists) @ !! eximd k @ exp @ Lmpd (anwl next) @ !! eximd w2 @ exp @ Lsyl longer @ iand
						(iand (Lsyl anr anll) anlr) anr))
				(side #"r34b_due Y p r bit n /\ pNat n /\ pNat y /\ r34b_runs Y p r tr n y /\ ~ paLT n (ms y) -> pNat n /\ pNat y /\ ~ paLT n (ms y)"
					(iand (Lsyl (iand anlr anr) anll) anr))
				(before #"r34b_due Y p r bit n /\ pNat n /\ pNat y /\ r34b_runs Y p r tr n y /\ ~ paLT n (ms y) -> E. j E. w (j = y /\ a64_reach Y p r tr j w)"
					(Lmpd (Lsyl behind side) anlr))
				(exp @ exp @ Lmpd before @ !! opsElim j @ !! opsElim w @ exp @ Lsyl step @ iand
					(anwl (iand (Lsyl (iand anll anr) anll) (Lsyl room side))) anr)))
		(theorem F r34b_runsAll ((Y class) (p r bit n set) (bound tr y set))
			#"E. y y = Y /\ (pNat n /\ r34b_due Y p r bit n) -> pNat n -> r34b_runs Y p r tr n n"
			(fresh
				'(interpIndD r34b_runsCong r34b_runsCong r34b_runsCong r34b_runsCong (Lsyl r34b_runs0 anl)
					(Lsyl r34b_runsS (iand (iand (Lsyl anrr anl) (Lsyl anrl anl)) anr)))))
		# So some run takes `n` steps, and is at the `exit` call then
		(theorem F r34b_lastRun ((Y class) (p r bit n set) (bound tr j w y set))
			#"E. y y = Y /\ (pNat n /\ r34b_due Y p r bit n) -> E. j E. w (j = n /\ a64_reach Y p r tr j w)"
			'(Lmpd (Lsyl ordIrrefl anrl) (Lmpd anrl r34b_runsAll)))
		(theorem F r34b_lastExit ((Y class) (p r bit n set) (bound tr j w q s m set))
			#"pNat n /\ r34b_due Y p r bit n /\ (j = n /\ a64_reach Y p r tr j w) -> E. q E. s E. m (a64_cfg q s m tr w /\ x_exitStep m q s bit)"
			'(sylc r34b_dueExit (iand (iand anlr (mpbird (Lsyl bNatCong anrl) anll)) anrr) anrl))
		(theorem F r34b_noTrace ((q s m tr w set) (bound t set))
			#"a64_cfg q s m tr w /\ zEmpty tr -> E. t (a64_cfg q s m t w /\ zEmpty t)"
			'(!! put t @ exp @ iand (mpbird (Lsyl bkM_cfgT anl) anrl) (mpbird (Lsyl emptyCong anl) anrr)))
		(theorem F r34b_silentExit ((Y class) (p r bit set) (bound tr j w q s m set))
			#"zEmpty tr /\ a64_reach Y p r tr j w /\ (a64_cfg q s m tr w /\ x_exitStep m q s bit) -> bkB_nativeExit Y p r bit"
			(fresh
				'(Lsyl iex @ iand anll @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @
					Lmpd (Lsyl r34b_noTrace (iand anrl anll)) @ eximd @ exp @ iand
					(iand (Lsyl anlr anl) anr) (Lsyl anrr anl))))
		(theorem F pub r34b_mustRun ((Y class) (p r bit set)) #"r34b_must Y p r bit -> bkB_nativeExit Y p r bit"
			(proof
				(split #"r34b_must Y p r bit -> E. y y = Y /\ E. n (pNat n /\ r34b_due Y p r bit n)" r34b_mustDue)
				(one #"E. y y = Y /\ (pNat n /\ r34b_due Y p r bit n) -> bkB_nativeExit Y p r bit"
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
			#"pNat i /\ r34b_due Y p r bit n /\ (j = i /\ a64_reach Y p r tr j w) -> ~ paLT n i"
			'(mpbid (noteqd (Lsyl ordLtCongR anrl))
				(Lsyl r34b_dueStay (iand (iand anlr (mpbird (Lsyl bNatCong anrl) anll)) anrr))))
		(theorem F r34b_notShorter ((Y class) (p r b1 b2 n1 n2 set) (bound y set))
			#"E. y y = Y /\ (pNat n1 /\ r34b_due Y p r b1 n1) /\ r34b_due Y p r b2 n2 -> ~ paLT n2 n1"
			(fresh
				'(Lmpd (Lsyl r34b_lastRun anl) @ opsElim @ opsElim @ exp @ Lsyl r34b_notBefore @ iand
					(iand (Lsyl anrl anll) anlr) anr)))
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
				(last #"E. y y = Y /\ (pNat n1 /\ r34b_due Y p r b1 n1) /\ (pNat n2 /\ r34b_due Y p r b2 n2) /\ (j = n1 /\ a64_reach Y p r tr j w) -> b1 = b2"
					(Lmpd (Lsyl r34b_lastExit (iand (Lsyl anr anll) anr)) @ !! opsElim q @ !! opsElim s @ !! opsElim m @ exp @
						Lmpd (Lsyl r34b_lastExit (anwl (iand anlr (iand (mEqTrd anrl (Lsyl equal anl)) anrr)))) @
						!! opsElim q2 @ !! opsElim s2 @ !! opsElim m2 @ exp @ Lsyl r34b_exitOne (iand anlr anr)))
				(one #"E. y y = Y /\ (pNat n1 /\ r34b_due Y p r b1 n1) /\ (pNat n2 /\ r34b_due Y p r b2 n2) -> b1 = b2"
					(Lmpd (Lsyl r34b_lastRun anl) @ !! opsElim j @ !! opsElim w (exp last)))
				(exp @ !! opsUse n1 (Lsyl anr (Lsyl split1 anl)) @ !! opsUse n2 (Lsyl anr (Lsyl split2 anlr)) @ Lsyl one @
					iand (iand (Lsyl anl (Lsyl split1 an3l)) anlr) anr)))))
