# Copied from R3.4b/noLoop.scm for the byte backend; this is the source
(define-library (e2e forward noLoop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (e2e forward r34t) F) e2e/forward/r34t:)
		(prefix (only (e2e forward det) F) e2e/forward/det:)
		(prefix (only (e2e forward bootLock) F) e2e/forward/bootLock:)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-nat))
	(export F)
	(begin
		(define F (unit "e2e/forward/noLoop"))
		(import-unit F e2e/forward/r34t:F)
		(import-unit F e2e/forward/det:F)
		(import-unit F e2e/forward/bootLock:F)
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

		# What `r34b_must` says of a run to its step `n`, and of every state reached in `j` steps
		(def F local r34b_wit ((Y class) (p r bit n set) (dummy tr w q s m set)) wff
			#"E. tr E. w ((zEmpty tr /\ p4c_reach Y p r tr n w) /\ E. q E. s E. m (a64_cfg q s m tr w /\ x_exitStep m q s bit))")
		(def F local r34b_due ((Y class) (p r bit n set) (dummy tr j w q s m w2 o set)) wff
			#"A. tr A. j A. w (pNat j -> p4c_reach Y p r tr j w -> E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) \/ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))))")
		(theorem F r34b_mustDue ((Y class) (p r bit set) (bound y n set))
			#"r34b_must Y p r bit -> E. y y = Y /\ E. n ((pNat n /\ r34b_wit Y p r bit n) /\ r34b_due Y p r bit n)" 'Lid)
		(theorem F r34b_dueAt ((Y class) (p r bit n set) (bound tr j w q s m w2 o set))
			#"r34b_due Y p r bit n -> pNat j -> p4c_reach Y p r tr j w -> E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) \/ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step)))))"
			'(Lsyl eal (Lsyl eal eal)))
		(theorem F r34b_reachNat ((Y class) (p r tr j w set)) #"p4c_reach Y p r tr j w -> pNat j"
			'(!! eex aux1 @ !! eex aux2 @ Lsyl (Lsyl indNatCv xi_foldFin) anr))
		(theorem F r34b_noTrace ((q s m tr w set) (bound t set))
			#"a64_cfg q s m tr w /\ zEmpty tr -> E. t (a64_cfg q s m t w /\ zEmpty t)"
			'(!! put t @ exp @ iand (mpbird (Lsyl bkM_cfgT anl) anrl) (mpbird (Lsyl emptyCong anl) anrr)))
		(theorem F r34b_silentExit ((Y class) (p r bit set) (bound tr j w q s m set))
			#"zEmpty tr /\ p4c_reach Y p r tr j w /\ (a64_cfg q s m tr w /\ x_exitStep m q s bit) -> p4t_nativeExit Y p r bit"
			'(Lsyl iex @ iand anll @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @
				Lmpd (Lsyl r34b_noTrace (iand anrl anll)) @ !! eximd aux1 @ exp @ iand
				(iand (Lsyl anlr anl) anr) (Lsyl anrr anl)))
		(theorem F r34b_witRun ((Y class) (p r bit set) (bound n set)) #"r34b_wit Y p r bit n -> p4t_nativeExit Y p r bit"
			'(!! eex aux1 @ !! eex aux2 @ imp @ !! opsElim aux3 @ !! opsElim aux4 @ !! opsElim aux5 @ exp @ Lsyl r34b_silentExit @ iand
				(iand (Lsyl anl anl) (Lsyl anr anl)) anr))
		(theorem F pub r34b_mustRun ((Y class) (p r bit set)) #"r34b_must Y p r bit -> p4t_nativeExit Y p r bit"
			'(Lsyl (!! eex aux2 @ Lsyl r34b_witRun @ Lsyl anr anl) (Lsyl anr (!! r34b_mustDue aux1 aux2))))

		# A state at the `exit` call is at step `n`, with the trace and status of `r34b_must`
		(theorem F r34b_exitOne ((q s m q2 s2 m2 t t2 w b1 b2 set))
			#"(a64_cfg q s m t w /\ x_exitStep m q s b1) /\ (a64_cfg q2 s2 m2 t2 w /\ x_exitStep m2 q2 s2 b2) -> b1 = b2"
			(proof
				(bank #"(a64_cfg q s m t w /\ x_exitStep m q s b1) /\ (a64_cfg q2 s2 m2 t2 w /\ x_exitStep m2 q2 s2 b2) -> s = s2"
					(Lsyl anrl (sylc bkM_cfgInj anll anrl)))
				(status #"x_exitStep m q s b1 -> x_reg s x_rdi = b1" anrl)
				(status2 #"x_exitStep m2 q2 s2 b2 -> x_reg s2 x_rdi = b2" anrl)
				(mEqTrd (opsSym (Lsyl status anlr)) (mEqTrd (bkM_regD bank) (Lsyl status2 anrr)))))
		(theorem F r34b_ud2M ((M K P class)) #"M = K -> (x_ud2 M P <-> x_ud2 K P)" (proof (by cong)))
		(theorem F r34b_ud2P ((M P Q class)) #"P = Q -> (x_ud2 M P <-> x_ud2 M Q)" (proof (by cong)))
		(theorem F r34b_exitUd ((M P R B class)) #"x_exitStep M P R B -> ~ x_ud2 M P" '(Lsyl (Lcon2 x_ud2Sys) anll))
		(theorem F r34b_dueStop ((Y class) (p r bit n q s m t b set) (bound tr j w set))
			#"r34b_due Y p r bit n /\ pNat n /\ (p4c_reach Y p r tr j w /\ (a64_cfg q s m t w /\ x_exitStep m q s b)) -> j = n /\ (tr = t /\ bit = b)"
			(proof
				(at #"r34b_due Y p r bit n /\ pNat n /\ (p4c_reach Y p r tr j w /\ (a64_cfg q s m t w /\ x_exitStep m q s b)) -> E. q2 E. s2 E. m2 (a64_cfg q2 s2 m2 tr w /\ ((paLT j u100 /\ (x_ud2 m2 q2 \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) \/ ((~ paLT n j /\ (j = n -> x_exitStep m2 q2 s2 bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step)))))"
					(Lmpd (Lsyl anl anr) (Lmpd (Lsyl r34b_reachNat (Lsyl anl anr)) (Lsyl r34b_dueAt anll))))
				(same #"a64_cfg q s m t w /\ a64_cfg q2 s2 m2 tr w -> q2 = q /\ (s2 = s /\ (m2 = m /\ tr = t))" (sylc bkM_cfgInj anr anl))
				(halt #"a64_cfg q s m t w /\ x_exitStep m q s b -> ~ E. w2 E. o (zOp w w2 o /\ o e. p4c_step)" (imp r34b_exitHalts))
				(noUd #"(a64_cfg q s m t w /\ x_exitStep m q s b) /\ a64_cfg q2 s2 m2 tr w -> ~ x_ud2 m2 q2"
					(mpbird (noteqd (bitrd (Lsyl r34b_ud2M (Lsyl anl (Lsyl anrr (Lsyl same (iand anll anr)))))
						(Lsyl r34b_ud2P (Lsyl anl (Lsyl same (iand anll anr))))))
						(Lsyl r34b_exitUd anlr)))
				(early #"(a64_cfg q s m t w /\ x_exitStep m q s b) /\ (paLT j u100 /\ (x_ud2 m2 q2 \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) /\ a64_cfg q2 s2 m2 tr w -> j = n /\ (tr = t /\ bit = b)"
					(Lmpd (Lsyl anr anlr)
						(eord (exp (sylc absurd (Lsyl noUd (iand an3l anlr)) anr)) (exp (sylc absurd (Lsyl halt an3l) anr)))))
				(level #"pNat n /\ pNat j /\ ~ paLT n j /\ ~ paLT j n -> j = n"
					(Lmpd (sylc xi_tri an3l (Lsyl anlr anl)) (eord (eord idd (exp (sylc absurd (Lsyl anr anl) anr))) (exp (sylc absurd (Lsyl anlr anl) anr)))))
				(eq #"pNat n /\ pNat j /\ (a64_cfg q s m t w /\ x_exitStep m q s b) /\ a64_cfg q2 s2 m2 tr w /\ ((~ paLT n j /\ (j = n -> x_exitStep m2 q2 s2 bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) -> j = n"
					(Lsyl level (iand (iand an3l (Lsyl anll anr)) (mtand (Lsyl halt (Lsyl anr anll)) (Lmpd anr (Lsyl anr (Lsyl anr anl)))))))
				(late #"pNat n /\ pNat j /\ (a64_cfg q s m t w /\ x_exitStep m q s b) /\ a64_cfg q2 s2 m2 tr w /\ ((~ paLT n j /\ (j = n -> x_exitStep m2 q2 s2 bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) -> j = n /\ (tr = t /\ bit = b)"
					(iand eq (iand (Lsyl anr (Lsyl anrr (Lsyl same (iand (Lsyl anl (Lsyl anr anll)) anlr))))
						(Lsyl r34b_exitOne (iand (iand anlr (Lmpd eq (Lsyl anlr anr))) (Lsyl anr anll))))))
				(Lmpd at @ !! opsElim q2 @ !! opsElim s2 @ !! opsElim m2 @ exp @ Lmpd (Lsyl anr anr) @ eord
					(exp (Lsyl early (iand (iand (Lsyl anr (Lsyl anr anll)) anr) (Lsyl anl anlr))))
					(exp (Lsyl late (iand (iand (iand (iand (Lsyl anlr anll) (Lsyl r34b_reachNat (Lsyl anl (Lsyl anr anll)))) (Lsyl anr (Lsyl anr anll))) (Lsyl anl anlr)) anr))))))
		# `r34b_dueStop` binds its trace, so the configuration's trace is a copy
		(theorem F r34b_witDue ((Y class) (p r b1 b2 n2 set) (bound n1 set))
			#"r34b_wit Y p r b1 n1 -> pNat n2 /\ r34b_due Y p r b2 n2 -> b2 = b1"
			'(!! eex aux1 @ !! eex aux2 @ imp @ com23 @ exp @ !! opsElim aux3 @ !! opsElim aux4 @ !! opsElim aux5 @ exp @
				!! opsUse aux6 (La1i ir_setIsSet) @ Lsyl anrr @ Lsyl r34b_dueStop @ iand
				(iand (Lsyl anr (Lsyl anr anll)) (Lsyl anl (Lsyl anr anll)))
				(iand (Lsyl anr an3l)
					(iand (mpbid (Lsyl bkM_cfgT (Lsyl (bi1i mSetEq) (opsSym anr))) (Lsyl anl (Lsyl anr anl))) (Lsyl anr (Lsyl anr anl))))))
		(theorem F pub r34b_mustBit ((Y class) (p r b1 b2 set)) #"r34b_must Y p r b1 -> r34b_must Y p r b2 -> b1 = b2"
			'(exp @ Lmpd (Lsyl anr (Lsyl (!! r34b_mustDue aux1 aux2) anr)) @ !! opsElim aux2 @ exp @
				Lmpd (Lsyl anr (Lsyl (!! r34b_mustDue aux3 aux4) (Lsyl anl anl))) @
				!! opsElim aux4 @ exp @ opsSym @ sylc r34b_witDue (Lsyl anlr anr) (iand (Lsyl anll (Lsyl anr anl)) (Lsyl anr (Lsyl anr anl)))))
		(theorem F r34b_runDue ((Y class) (p r bit n b2 set) (bound tr set))
			#"pNat n /\ r34b_due Y p r bit n -> p4c_run Y p r tr b2 -> zEmpty tr /\ bit = b2"
			(let ((st '(Lsyl r34b_dueStop
						(iand (iand (Lsyl anr anl) (Lsyl anl anl)) (iand (Lsyl anll anr) (iand (Lsyl anl (Lsyl anlr anr)) (Lsyl anr anr)))))))
				`(!! opsElim aux1 @ !! opsElim aux2 @ !! opsElim aux3 @ !! opsElim aux4 @ !! opsElim aux5 @ !! opsElim aux6 @ exp @ iand
					(mpbird (Lsyl emptyCong (Lsyl (bi1i mSetEq) (Lsyl anrl ,st))) (Lsyl anr (Lsyl anlr anr))) (Lsyl anrr ,st))))
		(theorem F pub r34b_mustEvery ((Y class) (p r bit b2 set) (bound tr set))
			#"r34b_must Y p r bit -> p4c_run Y p r tr b2 -> zEmpty tr /\ bit = b2"
			'(Lsyl (!! eex aux2 (Lsyl r34b_runDue (iand anll anr))) (Lsyl anr (!! r34b_mustDue aux1 aux2))))
		(def F local r34b_endD ((tr w j bit set) (dummy q s m set)) wff
			#"E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ x_ud2 m q) \/ x_exitStep m q s bit))")
		(theorem F r34b_dueBound ((Y class) (p r bit n set) (bound tr j w w2 o set))
			#"pNat n /\ r34b_due Y p r bit n /\ p4c_reach Y p r tr j w -> ~ paLT (pAdd n u100) j /\ (r34b_endD tr w j bit \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))"
			(proof
				(jn #"pNat n /\ r34b_due Y p r bit n /\ p4c_reach Y p r tr j w -> pNat j" (Lsyl r34b_reachNat anr))
				(low #"pNat n /\ pNat j /\ paLT j u100 -> ~ paLT (pAdd n u100) j"
					(mpbid (noteqd (Lsyl word_ltCongL (Daddcom (La1i tu100) anll)))
						(Lmpd (sylc xs_asym anlr anr) (Lmpd anll (La1i (ax_mp tu100 bkS_fgeFs))))))
				(high #"pNat n /\ ~ paLT n j -> ~ paLT (pAdd n u100) j" (Lmpd anr (Lmpd (La1i tu100) (Lsyl bkS_fgeFs anl))))
				(start #"pNat n /\ pNat j /\ (a64_cfg q s m tr w /\ ((paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) \/ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))) /\ (paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) -> ~ paLT (pAdd n u100) j /\ (r34b_endD tr w j bit \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))"
					(iand (Lsyl low (iand (iand (Lsyl anll anl) (Lsyl anlr anl)) anrl))
						(Lmpd anrr (eord (exp (Lsyl orl (Lsyl (!! iex q) @ Lsyl (!! iex s) @ Lsyl (!! iex m) @ iand (Lsyl anl (Lsyl anr (Lsyl anl anl))) (Lsyl orl (iand (Lsyl anrl anl) anr)))))
							(exp (Lsyl orr anr))))))
				(rest #"pNat n /\ pNat j /\ (a64_cfg q s m tr w /\ ((paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) \/ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))) /\ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) -> ~ paLT (pAdd n u100) j /\ (r34b_endD tr w j bit \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))"
					(iand (Lsyl high (iand (Lsyl anll anl) (Lsyl anll anr)))
						(Lmpd (sylc xi_tri (Lsyl anll anl) (Lsyl anlr anl))
							(eord
								(eord (exp (Lsyl orl (Lsyl (!! iex q) @ Lsyl (!! iex s) @ Lsyl (!! iex m) @ iand (Lsyl anl (Lsyl anr (Lsyl anl anl))) (Lsyl orr (Lmpd anr (Lsyl anlr (Lsyl anr anl)))))))
									(exp (Lsyl orr (Lmpd anr (Lsyl anr (Lsyl anr anl))))))
								(exp (sylc absurd (Lsyl anll (Lsyl anr anl)) anr))))))
				(Lmpd (Lmpd anr (Lmpd jn (Lsyl r34b_dueAt anlr))) @ !! opsElim q @ !! opsElim s @ !! opsElim m @ exp @
					Lmpd (Lsyl anr anr) @ eord
					(exp (Lsyl start (iand (iand (iand (Lsyl anll (Lsyl anl anl)) (Lsyl jn (Lsyl anl anl))) (Lsyl anr anl)) anr)))
					(exp (Lsyl rest (iand (iand (iand (Lsyl anll (Lsyl anl anl)) (Lsyl jn (Lsyl anl anl))) (Lsyl anr anl)) anr))))))
		(def F local r34b_boundD ((Y class) (p r bit set) (dummy n tr j w w2 o set)) wff
			#"E. n (pNat n /\ A. tr A. j A. w (p4c_reach Y p r tr j w -> ~ paLT n j /\ (r34b_endD tr w j bit \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))")
		(theorem F r34b_mustBoundD ((Y class) (p r bit set)) #"r34b_must Y p r bit -> r34b_boundD Y p r bit"
			'(Lsyl (!! eex aux2 @ !! opsUseNat n (sylc pAddNat anll (La1i tu100)) @ Lsyl (!! iex n) @ iand
					(Lsyl indNatCv (Lsyl anl anr))
					(!! iald tr @ !! iald j @ !! iald w @ exp @ mpbird
						(aneq1d (noteqd (Lsyl word_ltCongL (Lsyl anr (Lsyl anr anl)))))
						(Lsyl (!! r34b_dueBound _ _ _ aux3 aux4) (iand (iand (Lsyl anll (Lsyl anl anl)) (Lsyl anr (Lsyl anl anl))) anr))))
				(Lsyl anr (!! r34b_mustDue aux1 aux2))))
		(theorem F pub r34b_mustBound ((Y class) (p r bit set) (bound n tr j w q s m w2 o set))
			#"r34b_must Y p r bit -> E. n (pNat n /\ A. tr A. j A. w (p4c_reach Y p r tr j w -> ~ paLT n j /\ (E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ x_ud2 m q) \/ x_exitStep m q s bit)) \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))"
			'r34b_mustBoundD)

		# --A silent run to the `exit` call fixes every run: through the startup to block 0, then in lockstep, RFLAGS aside

		(define r34b-body
			"E. q E. s E. m (a64_cfg q s m tr w /\\ ((paLT j u100 /\\ (x_ud2 m q \\/ E. w2 E. o (zOp w w2 o /\\ o e. p4c_step))) \\/ ((~ paLT n j /\\ (j = n -> x_exitStep m q s bit)) /\\ (paLT j n -> E. w2 E. o (zOp w w2 o /\\ o e. p4c_step)))))")
		(theorem F r34b_ltLe ((A B C class)) #"pNat A -> pNat B -> pNat C -> paLT A B -> ~ paLT C B -> paLT A C"
			'(exp @ exp @ exp @ exp @ Lmpd (sylc xi_tri (Lsyl anr anll) (Lsyl anr an3l)) @ eord
				(eord (exp (mpbid (Lsyl ordLtCongR anr) (Lsyl anlr anl))) (exp (Lmpd anr (Lmpd (Lsyl anlr anl) (Lsyl ordTrans (Lsyl an4l anl))))))
				(Lsyl absurd anr)))
		(theorem F r34b_leLt ((A B C class)) #"pNat A -> pNat B -> ~ paLT B A -> paLT B C -> paLT A C"
			'(exp @ exp @ exp @ Lmpd (sylc xi_tri (Lsyl anr anll) an3l) @ eord
				(eord (exp (mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl))) (exp (Lmpd (Lsyl anr anl) (Lmpd anr (Lsyl ordTrans (Lsyl an3l anl))))))
				(Lsyl absurd anlr)))
		(theorem F r34b_ltShift ((A B C class)) #"pNat A -> pNat B -> pNat C -> paLT A B -> paLT (pAdd C A) (pAdd C B)"
			'(exp @ exp @ exp @ mpbird (bitrd (Lsyl word_ltCongL (Daddcom anlr an3l)) (Lsyl ordLtCongR (Daddcom anlr anllr)))
				(Lmpd anr (sylc bkP4_ltAddR an3l anlr))))
		(theorem F r34b_late ((d set)) #"pNat d -> paLT d u10 -> paLT (pAdd bl_steps d) u100"
			`(exp @ mpbird (Lsyl word_ltCongL (Daddcom (La1i ,(bkM-nat 50)) anl)) @
				Lmpd (La1i (mpbir (word_ltCongL ,(bkM-add 16 50)) ,(bkM-lt 66 256))) @
				Lmpd (Lmpd anr (sylc bkP4_ltAddR anl (La1i ,(bkM-nat 50)))) @ Lsyl ordTrans (sylc pAddNat anl (La1i ,(bkM-nat 50)))))
		(theorem F r34b_grownSeq ((M L A class)) #"x_grown M L A -> x_seq A" (with-dummies (aux1) 'anll))
		(theorem F r34b_grownSz ((M L A class)) #"x_grown M L A -> x_len A = pAdd (x_pageUp (x_len M)) (x_pageUp L)"
			(with-dummies (aux1) 'anlr))
		# The grown memory is longer than the image, so it is never the image
		(theorem F r34b_grownLen ((L D class) (m set))
			#"p4c_ok L D -> x_grown (p4c_image L D) (p4_extent (p4c_total L) D) m -> ~ x_len m = x_len (p4c_image L D)"
			(let* ((lay '(Lsyl p4cI_layout anl)) (parts `(Lsyl anl ,lay))
					(nI `(Lsyl bytes_nat (Lsyl x_seqView (Lsyl p4_exact ,lay)))) (nX `(Lsyl p4_extentNat ,parts))
					(spI `(Lsyl (!! x_pageUpSpec aux1) ,nI)) (spX `(Lsyl (!! x_pageUpSpec aux2) ,nX))
					(nP `(Lsyl anll ,spI)) (nQ `(Lsyl anll ,spX))
					(nZ `(sylc pAddNat (Lsyl bytes_nat (Lsyl p4_oldSeq ,parts)) (La1i bkS_sumNat)))
					(zE `(La1i (ax_mp (ax_mp bkL_tenNat (ax_mp x_elf78Nat bkS_fnlt))
						(ax_mp ,(bkM-lt 0 120) (ax_mp p4_hdrNat (ax_mp x_elf78Nat (ax_mp pZeroNat r34b_ltLe)))))))
					(zX `(Lmpd (sylc bkS_fnlt (La1i p4_hdrNat) ,nZ) (Lmpd ,zE (Lmpd ,nX (Lmpd (La1i p4_hdrNat) (La1i (ax_mp pZeroNat r34b_ltLe)))))))
					(zQ `(Lmpd (Lsyl anrl ,spX) (Lmpd ,zX (Lmpd ,nQ (Lmpd ,nX (La1i (ax_mp pZeroNat r34b_ltLe)))))))
					(pq `(Lmpd ,zQ (sylc p4t_ltPlus ,nP ,nQ)))
					(il `(Lmpd ,pq (Lmpd (Lsyl anrl ,spI) (sylc r34b_leLt ,nI ,nP)))))
				`(exp @ mtand (Lsyl ordIrrefl ,nI)
					(mpbid (Lsyl ordLtCongR (mEqTrd (opsSym (Lsyl r34b_grownSz (Lsyl anr anl))) anr)) (Lsyl ,il anl)))))
		(theorem F r34b_grownFun ((M L A B class)) #"x_grown M L A /\ x_grown M L B -> A = B"
			'(sylc nl_seqExt
				(iand (Lsyl r34b_grownSeq anl)
					(mpbird (Lsyl xSqCong (mEqTrd (Lsyl r34b_grownSz anl) (opsSym (Lsyl r34b_grownSz anr)))) (Lsyl r34b_grownSeq anr)))
				(!! iald aux1 @ exp @ casesda
					(mEqTrd (Lmpd anr (Lmpd anlr (Lsyl p4cI_grownAt an3l)))
						(opsSym (Lmpd anr (Lmpd anlr (Lsyl p4cI_grownAt (Lsyl anr anll))))))
					(mEqTrd (Lmpd anr (Lmpd anlr (Lsyl p4cI_grownZero an3l)))
						(opsSym (Lmpd anr (Lmpd anlr (Lsyl p4cI_grownZero (Lsyl anr anll)))))))))
		(theorem F r34b_regJ ((R J K class)) #"J = K -> x_reg R J = x_reg R K" (proof (by cong)))
		# 2 banks at block 0 from 1 start bank agree but for RFLAGS
		(theorem F r34b_b0Same ((L D class) (r s t set)) #"bl_b0 L D r s /\ bl_b0 L D r t -> nl_eq s t"
			(let* ((lefts (λ (n) (let loop ((n n) (e 'Lid)) (if (= n 0) e (loop (- n 1) `(Lsyl ,e anl))))))
					(pk '(Lsyl anl anl))
					(paths
						(list `(Lsyl anll (Lsyl anl ,pk)) `(Lsyl anlr (Lsyl anl ,pk)) `(Lsyl anrl (Lsyl anl ,pk)) `(Lsyl anrr (Lsyl anl ,pk))
							`(Lsyl anll (Lsyl anr ,pk)) `(Lsyl anlr (Lsyl anr ,pk)) `(Lsyl anrl (Lsyl anr ,pk)) `(Lsyl anrr (Lsyl anr ,pk))))
					(neg (λ (k) `(Lsyl anr ,(lefts (- 7 k)))))
					(kept
						`(iand (iand (iand ,(neg 0) ,(neg 1)) (iand ,(neg 7) (Lsyl anr ,(lefts 8))))
							(iand (iand ,(neg 2) ,(neg 3)) (iand (iand ,(neg 4) ,(neg 5)) ,(neg 6)))))
					(bs (λ (n) `(Lsyl anll ,(lefts n)))) (bt (λ (n) `(Lsyl anlr ,(lefts n))))
					(final
						`(mEqTrd (Lmpd ,kept (Lsyl (!! eal j) (Lsyl (Lsyl anr anl) ,(bs 8))))
							(opsSym (Lmpd ,kept (Lsyl (!! eal j) (Lsyl (Lsyl anr anl) ,(bt 8)))))))
					(cases
						(let loop ((k 0) (ps paths))
							(if (= k 8) final
								`(casesda
									(mEqTrd (Lsyl r34b_regJ anr)
										(mEqTrd (Lsyl ,(car ps) ,(bs (+ k 1))) (opsSym (mEqTrd (Lsyl r34b_regJ anr) (Lsyl ,(car ps) ,(bt (+ k 1)))))))
									,(loop (+ k 1) (cdr ps)))))))
				`(iand (!! iald j @ exp ,cases) (iand (Lsyl anr anl) (Lsyl anr anr)))))
		(theorem F r34b_tie ((L D class) (r te tr a b set))
			#"bl_at0 L D r te a -> bl_at0 L D r tr b -> nl_cfgs te tr a b"
			'(!! eex aux1 @ !! eex aux2 @ !! eex aux3 @ !! opsElim aux4 @ !! opsElim aux5 @ !! opsElim aux6 @ exp @
				Lsyl (!! iex aux1) @ Lsyl (!! iex aux3) @ Lsyl (!! iex aux2) @ Lsyl (!! iex aux5) @ iand
				(iand (Lsyl anl anl)
					(mpbird
						(Lsyl nl_cfgD (iand (mEqTrd (Lsyl anll (Lsyl anr anl)) (opsSym (Lsyl anll (Lsyl anr anr))))
							(iand (La1i mEqId) (Lsyl r34b_grownFun (iand (Lsyl anlr (Lsyl anr anl)) (Lsyl anlr (Lsyl anr anr)))))))
						(Lsyl anl anr)))
				(Lsyl r34b_b0Same (iand (Lsyl anrr anl) (Lsyl anrr anr)))))

		# The start as loaded: image, start rip and bank, first configuration
		(def F local r34b_base ((L D class) (p r m tr c set)) wff
			#"((p4c_ok L D /\ a64_start (p4c_image L D) p) /\ x_state (p4c_image L D) p r) /\ (m = p4c_image L D /\ a64_cfg p r m tr c)")
		(theorem F r34b_boot1 ((L D class) (p r m tr c j w set) (bound q s k w2 set))
			#"r34b_base L D p r m tr c -> foldVal c p4c_step j w -> paLT j bl_steps -> E. q E. s E. k (a64_cfg q s k tr w /\ (x_ud2 k q \/ E. w2 iterEdge w w2 p4c_step))"
			'(exp @ exp @ Lmpd anr @ Lmpd anlr @ Lmpd (Lsyl anrr anll) @ Lmpd (Lsyl anrl anll) @ Lmpd (Lsyl anlr anll) @
				Lmpd (Lsyl anllr anll) @ Lsyl bl_boot1 (Lsyl an3l anll)))
		(theorem F r34b_boot2 ((L D class) (p r m tr c j w set))
			#"r34b_base L D p r m tr c -> foldVal c p4c_step j w -> j = bl_steps -> bl_at0 L D r tr w \/ bl_dies tr w"
			'(exp @ exp @ Lmpd anr @ Lmpd anlr @ Lmpd (Lsyl anrr anll) @ Lmpd (Lsyl anrl anll) @ Lmpd (Lsyl anlr anll) @
				Lmpd (Lsyl anllr anll) @ Lsyl bl_boot2 (Lsyl an3l anll)))
		# The `exit` call is no `ud2` and has no successor
		(theorem F r34b_deadAt ((te w bit q2 s2 k2 set) (bound w2 set))
			#"nl_exits te w bit -> a64_cfg q2 s2 k2 te w -> ~ (x_ud2 k2 q2 \/ E. w2 iterEdge w w2 p4c_step)"
			(let ((same '(sylc bkM_cfgInj anll anr)))
				`(!! eex aux1 @ !! eex aux2 @ !! eex aux3 @ exp @ Lsyl (bi2i notor) @ iand
					(mpbird (noteqd (bitrd (Lsyl r34b_ud2M (opsSym (Lsyl anrl (Lsyl anr ,same)))) (Lsyl r34b_ud2P (opsSym (Lsyl anl ,same)))))
						(Lsyl r34b_exitUd (Lsyl anr anl)))
					(!! nexd w2 (Lsyl nl_stuck anl)))))
		(theorem F r34b_deadAll ((te w bit set) (bound q s k w2 set))
			#"nl_exits te w bit -> ~ E. q E. s E. k (a64_cfg q s k te w /\ (x_ud2 k q \/ E. w2 iterEdge w w2 p4c_step))"
			'(!! nexd q @ !! nexd s @ !! nexd k @ inotda @ Lsyl (con3 anr) @ Lmpd (Lsyl anl anr) (Lsyl r34b_deadAt anl)))
		(theorem F r34b_stepOr ((M P class) (w set) (bound w2 o set))
			#"x_ud2 M P \/ E. w2 iterEdge w w2 p4c_step -> x_ud2 M P \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step)"
			'(eori orl (Lsyl orr (!! eximi w2 (bi2i r34b_edge)))))
		(theorem F r34b_early ((tr j w n bit set) (bound q s m w2 o set))
			(string-append "paLT j u100 /\\ E. q E. s E. m (a64_cfg q s m tr w /\\ (x_ud2 m q \\/ E. w2 iterEdge w w2 p4c_step)) -> " r34b-body)
			'(imp @ !! eximd q @ !! eximd s @ !! eximd m @ exp @ iand anrl @ orld @ iand anl (Lsyl r34b_stepOr anrr)))
		(theorem F r34b_atEq ((tr j w n bit set) (bound q s m w2 o set))
			(string-append "j = n /\\ pNat n /\\ nl_exits tr w bit -> " r34b-body)
			'(Lmpd anr @ !! eximd q @ !! eximd s @ !! eximd m @ exp @ iand anrl @ orrd @ iand
				(iand (mpbird (noteqd (Lsyl ordLtCongR (Lsyl anll anl))) (Lsyl ordIrrefl (Lsyl anlr anl))) (a1d anrr))
				(Lsyl absurd (mpbird (noteqd (Lsyl word_ltCongL (Lsyl anll anl))) (Lsyl ordIrrefl (Lsyl anlr anl))))))
		(theorem F r34b_atLess ((tr j w n bit set) (bound q s m w2 o set))
			(string-append "paLT j n /\\ pNat j /\\ (nl_at tr w /\\ E. w2 iterEdge w w2 p4c_step) -> " r34b-body)
			'(Lmpd (Lsyl anl anr) @ !! eximd q @ !! eximd s @ !! eximd m @ exp @ iand anr @ orrd @ iand
				(iand (sylc xs_asym (Lsyl anlr anl) (Lsyl anll anl))
					(Lsyl absurd (mtand (Lsyl ordIrrefl (Lsyl anlr anl)) (mpbird (Lsyl ordLtCongR anr) (Lsyl anll anll)))))
				(a1d (Lsyl (!! eximi w2 (bi2i r34b_edge)) (Lsyl anrr anl)))))

		# 2 runs from block 0: the known one ends at the `exit` call after `d` steps, the other is `e` steps long
		(def F local r34b_pair ((te tr a b d e wn w bit set)) wff
			#"((zEmpty te /\ nl_calms te a) /\ nl_cfgs te tr a b) /\ ((foldVal a p4c_step d wn /\ nl_exits te wn bit) /\ (foldVal b p4c_step e w /\ (finiteNat d /\ finiteNat e)))")
		(theorem F r34b_pNot ((te tr a b d e wn w bit set)) #"r34b_pair te tr a b d e wn w bit -> ~ paLT d e"
			'(casesd
				(exp @ Lmpd (Lmpd anr @ Lmpd (Lsyl anrl (Lsyl anr anl)) @ Lsyl nl_cutGet (Lsyl indNatCv (Lsyl anl (Lsyl anrr (Lsyl anr anl))))) @
					!! opsElim aux1 @ !! opsElim aux2 @ exp @ sylc absurd
					(Lsyl nl_exitStuck @ Lsyl nl_exitLock @ iand (Lsyl anlr (Lsyl anr anll))
						(Lmpd anrl (Lmpd (Lsyl anll (Lsyl anr anll)) (Lsyl nl_lockGet (Lsyl anl anll)))))
					anrr)
				(exp anr)))
		(theorem F r34b_pEq ((te tr a b d e wn w bit set)) #"r34b_pair te tr a b d e wn w bit /\ d = e -> nl_exits tr w bit"
			'(Lsyl nl_exitLock @ iand (Lsyl anlr (Lsyl anr anl)) @
				Lmpd (Lsyl nl_foldCopy (iand (iand anr (La1i (ax_mp mEqId (bi1i mSetEq)))) (Lsyl anrl (Lsyl anr anl)))) @
				Lmpd (Lsyl anll (Lsyl anr anl)) @ Lsyl nl_lockGet (Lsyl anl anl)))
		(theorem F r34b_pLess ((te tr a b d e wn w bit set) (bound w2 set))
			#"r34b_pair te tr a b d e wn w bit /\ paLT e d -> nl_at tr w /\ E. w2 iterEdge w w2 p4c_step"
			'(Lmpd (Lmpd anr @ Lmpd (Lsyl anll (Lsyl anr anl)) @ Lsyl nl_cutGet (Lsyl indNatCv (Lsyl anr (Lsyl anrr (Lsyl anr anl))))) @
				!! opsElim aux1 @ !! opsElim aux2 @ exp @
				Lmpd (Lmpd (Lsyl anrl (Lsyl anr anll)) (Lmpd anrl (Lsyl nl_lockGet (Lsyl anl anll)))) @ exp @
				iand (Lsyl nl_cfgsAt anr) @ Lmpd anr @ Lsyl nl_goLock @ iand
				(iand (Lsyl an3l (Lsyl anll anl)) (sylc nl_calmsAt (Lsyl anllr (Lsyl anll anl)) (Lsyl anrl anl)))
				(Lsyl anrr anl)))
		(theorem F r34b_pairBody ((te tr a b d e wn w bit h n j set) (bound q s m w2 o set))
			(string-append "r34b_pair te tr a b d e wn w bit /\\ ((pNat h /\\ n = pAdd h d) /\\ j = pAdd h e) -> " r34b-body)
			(let* ((nd '(Lsyl indNatCv (Lsyl anl (Lsyl anrr (Lsyl anr anl)))))
					(ne '(Lsyl indNatCv (Lsyl anr (Lsyl anrr (Lsyl anr anl)))))
					(nh '(Lsyl anll anr)) (neq '(Lsyl anlr anr)) (jeq '(Lsyl anr anr))
					(nN `(mpbird (Lsyl bNatCong ,neq) (sylc pAddNat ,nh ,nd)))
					(nJ `(mpbird (Lsyl bNatCong ,jeq) (sylc pAddNat ,nh ,ne))))
				`(Lmpd (sylc xi_tri ,ne ,nd) @ eord
					(eord
						(exp @ Lsyl r34b_atEq @ iand
							(iand (mEqTrd (Lsyl ,jeq anl) (mEqTrd (Lsyl Taddeq2 (opsSym anr)) (opsSym (Lsyl ,neq anl)))) (Lsyl ,nN anl))
							(Lsyl r34b_pEq (iand (Lsyl anl anl) anr)))
						(Lsyl absurd (Lsyl r34b_pNot anl)))
					(exp @ Lsyl r34b_atLess @ iand
						(iand
							(mpbird (bitrd (Lsyl word_ltCongL (Lsyl ,jeq anl)) (Lsyl ordLtCongR (Lsyl ,neq anl)))
								(Lmpd anr (Lmpd (Lsyl ,nh anl) (Lmpd (Lsyl ,nd anl) (Lsyl r34b_ltShift (Lsyl ,ne anl))))))
							(Lsyl ,nJ anl))
						(Lsyl r34b_pLess (iand (Lsyl anl anl) anr))))))

		# Memory after block 0 is longer than the image, and no state there calls `mmap`
		(def F local r34b_ctx ((L D class) (c0 w0 p r m te c set)) wff
			#"r34b_base L D p r m te c /\ (p4c_init L D c0 w0 /\ zEmpty te)")
		(theorem F r34b_noMm ((L D class) (c0 w0 p r m te c N v q s k u set))
			#"r34b_ctx L D c0 w0 p r m te c /\ ((foldVal c p4c_step N v /\ a64_cfg q s k u v) /\ ~ x_len k = x_len (p4c_image L D)) -> nl_noMm k q s"
			(let* ((base '(Lsyl anl anll)) (b (λ (x) `(Lsyl ,x ,base))))
				`(mtand anrr
					(Lsyl nl_lenCong @ Lmpd anr @ Lmpd (Lsyl anlr (Lsyl anr anl)) @ Lmpd (Lsyl anll (Lsyl anr anl)) @
						Lmpd ,(b 'anrr) @ Lmpd ,(b 'anrl) @ Lmpd ,(b 'anlr) @ Lmpd ,(b 'anllr) @ Lmpd (Lsyl anrl anll) @
						Lsyl (!! p4c_reachMm aux1 aux2 aux3) ,(b 'an3l)))))
		(def F local r34b_long ((L D class) (te v set) (dummy q s k set)) wff
			#"E. q E. s E. k (a64_cfg q s k te v /\ ~ x_len k = x_len (p4c_image L D))")
		(def F local r34b_from ((c v set) (dummy N set)) wff #"E. N foldVal c p4c_step N v")
		(theorem F r34b_lenStep ((L D class) (c0 w0 p r m te c N u v q1 s1 k1 set))
			#"r34b_ctx L D c0 w0 p r m te c /\ ((foldVal c p4c_step N u /\ iterEdge u v p4c_step) /\ (a64_cfg q1 s1 k1 te u /\ ~ x_len k1 = x_len (p4c_image L D))) -> r34b_long L D te v"
			'(Lmpd
				(Lsyl nl_quiet @ iand
					(iand (Lsyl anrl anr)
						(iand (Lsyl anrr anl) (Lsyl r34b_noMm (iand anl (iand (iand (Lsyl anll anr) (Lsyl anrl anr)) (Lsyl anrr anr))))))
					(Lsyl anlr anr)) @
				!! eximd q @ !! eximd s @ !! eximd k @ exp @ iand anrl
				(mpbird (noteqd (Lsyl Teqeq1 (Lsyl nl_insLen anrr))) (Lsyl anrr (Lsyl anr anl)))))
		(def F local r34b_lens ((L D class) (c0 w0 p r m te c a set) (J class) (dummy i v set)) wff
			#"A. i A. v (i = J -> foldVal a p4c_step i v -> r34b_from c v /\ r34b_long L D te v)")
		(theorem F r34b_lensCong ((L D class) (c0 w0 p r m te c a set) (J K class))
			#"J = K -> (r34b_lens L D c0 w0 p r m te c a J <-> r34b_lens L D c0 w0 p r m te c a K)"
			'(!! aleqd aux1 @ !! aleqd aux2 @ imeq1d Teqeq2))
		(theorem F r34b_lensAt ((L D class) (c0 w0 p r m te c a y set) (bound i v set))
			#"r34b_lens L D c0 w0 p r m te c a y -> i = y -> foldVal a p4c_step i v -> r34b_from c v /\ r34b_long L D te v"
			'(Lsyl eal eal))
		(theorem F r34b_lens0 ((L D class) (c0 w0 p r m te c a K0 set))
			#"r34b_ctx L D c0 w0 p r m te c /\ (foldVal c p4c_step K0 a /\ r34b_long L D te a) -> r34b_lens L D c0 w0 p r m te c a mz"
			(let ((va '(mpbid (Lsyl foldZeroEq (Lsyl nl_zeroAt anlr)) anr)))
				`(!! iald i @ !! iald v @ exp @ exp @ iand
					(!! put N @ exp @ mpbird (Lsyl foldL anl) @ mpbird (Lsyl foldR (Lsyl ,va anr)) (Lsyl anrl (Lsyl anll anr)))
					(Lmpd (Lsyl anrr anll) @ !! eximd q @ !! eximd s @ !! eximd k @ exp @ iand
						(mpbird (Lsyl bkM_cfgC (Lsyl ,va anl)) anrl) anrr))))
		(theorem F r34b_lensS ((L D class) (c0 w0 p r m te c a y set))
			#"r34b_ctx L D c0 w0 p r m te c -> r34b_lens L D c0 w0 p r m te c a y -> r34b_lens L D c0 w0 p r m te c a (ms y)"
			(let* ((ctx2 '(Lsyl anl an4l))
					(first
						'(Lmpd (Lsyl anl anr) @ !! opsElim N1 @ exp @ !! opsUseSucc N2 @ Lsyl (!! iex N2) @ Lmpd (Lsyl anrr an3l) @ Lmpd anr @
							Lsyl xi_foldSuccR (Lsyl anr anl)))
					(second
						`(Lmpd (Lsyl anl anr) @ !! opsElim N1 @ exp @ Lmpd (Lsyl anrr anl) @ !! opsElim q1 @ !! opsElim s1 @ !! opsElim k1 @
							exp @ Lsyl r34b_lenStep @ iand (Lsyl ,ctx2 an3l) (iand (iand (Lsyl anr anl) (Lsyl anrr an3l)) anr))))
				`(exp @ !! iald i @ !! iald v @ exp @ exp @ !! opsUse i2 (La1i ir_setIsSet) @
					Lmpd (Lmpd (Lsyl anr anl) (Lsyl nl_foldLast (iand (Lsyl anlr anl) anr))) @ !! opsElim u @ exp @
					Lmpd (Lmpd (Lsyl anl anr) (Lmpd (Lsyl anr anl) (Lsyl r34b_lensAt (Lsyl anr an4l)))) @ exp @
					iand ,first ,second)))
		(theorem F r34b_lensAll ((L D class) (c0 w0 p r m te c a K0 set) (J class))
			#"r34b_ctx L D c0 w0 p r m te c /\ (foldVal c p4c_step K0 a /\ r34b_long L D te a) -> pNat J -> r34b_lens L D c0 w0 p r m te c a J"
			'(!! interpIndD aux1 aux2 r34b_lensCong r34b_lensCong r34b_lensCong r34b_lensCong r34b_lens0 (Lsyl r34b_lensS anll)))
		(theorem F r34b_calms ((L D class) (c0 w0 p r m te c a K0 set))
			#"r34b_ctx L D c0 w0 p r m te c /\ (foldVal c p4c_step K0 a /\ r34b_long L D te a) -> nl_calms te a"
			'(!! iald j @ !! iald v @ exp @ !! opsUse aux1 (La1i ir_setIsSet) @
				Lmpd
					(Lmpd (mpbird (Lsyl foldL (Lsyl (bi1i mSetEq) anr)) (Lsyl anr anl))
						(Lmpd anr (Lsyl r34b_lensAt (sylc r34b_lensAll (Lsyl anl anl) (Lsyl (Lsyl indNatCv xi_foldFin) (Lsyl anr anl)))))) @ exp @
				Lmpd (Lsyl anl anr) @ !! opsElim N @ exp @ Lmpd (Lsyl anrr anl) @ !! eximd q @ !! eximd s @ !! eximd k @ exp @ iand anrl
				(Lsyl r34b_noMm (iand (Lsyl anl (Lsyl anl an4l)) (iand (iand (Lsyl anr anl) anrl) anrr)))))

		# The known run: from the start through `h` = block 0 to the `exit` call at step `n`
		(def F local r34b_known ((L D class) (c0 w0 p r bit te n wn m c h set)) wff
			#"(r34b_ctx L D c0 w0 p r m te c /\ h = bl_steps) /\ (foldVal c p4c_step n wn /\ nl_exits te wn bit)")
		(def F local r34b_mid ((L D class) (c0 w0 p r bit te n wn m c h a d set)) wff
			#"r34b_known L D c0 w0 p r bit te n wn m c h /\ (finiteNat d /\ (n = pAdd h d /\ (foldVal c p4c_step h a /\ foldVal a p4c_step d wn)))")
		(theorem F r34b_kGe ((L D class) (c0 w0 p r bit set) (bound te n wn m c h set))
			#"r34b_known L D c0 w0 p r bit te n wn m c h -> ~ paLT n h"
			'(mtand (Lsyl r34b_deadAll anrr)
				(Lmpd (mpbid (Lsyl ordLtCongR (Lsyl anlr anl)) anr) (Lmpd (Lsyl anrl anl) (Lsyl (!! r34b_boot1 aux1 aux2 aux3 aux4) (Lsyl anl (Lsyl anll anl)))))))
		(theorem F r34b_kSplit ((L D class) (c0 w0 p r bit set) (bound te n wn m c h a d set))
			#"r34b_known L D c0 w0 p r bit te n wn m c h -> E. a E. d (finiteNat d /\ (n = pAdd h d /\ (foldVal c p4c_step h a /\ foldVal a p4c_step d wn)))"
			`(Lmpd r34b_kGe (Lmpd anrl (Lsyl nl_split (mpbird (Lsyl bNatCong anlr) (La1i ,(bkM-nat 50)))))))
		(theorem F r34b_midAt0 ((L D class) (c0 w0 p r bit set) (bound te n wn m c h a d set))
			#"r34b_mid L D c0 w0 p r bit te n wn m c h a d -> bl_at0 L D r te a"
			'(Lmpd (Lmpd (Lsyl anlr anl) (Lmpd (Lsyl anl (Lsyl anrr anr)) (Lsyl r34b_boot2 (Lsyl anl (Lsyl anll anl))))) @ eord idd @ exp @
				sylc absurd (Lsyl (!! r34b_deadAll aux1 aux2 aux3 aux4) (Lsyl anrr (Lsyl anl anl)))
				(Lsyl anr (Lmpd (Lsyl anr (Lsyl anrr (Lsyl anr anl))) (Lsyl (Lsyl eal eal) anr)))))
		(theorem F r34b_midCalms ((L D class) (c0 w0 p r bit set) (bound te n wn m c h a d set))
			#"r34b_mid L D c0 w0 p r bit te n wn m c h a d -> nl_calms te a"
			'(Lsyl r34b_calms @ iand (Lsyl anll anl) @ iand (Lsyl anl (Lsyl anrr anr)) @ Lmpd r34b_midAt0 @
				!! eximd aux1 @ !! eximd aux2 @ !! eximd aux3 @ exp @ iand anrl
				(sylc r34b_grownLen (Lsyl an3l (Lsyl anl (Lsyl anll (Lsyl anl anl)))) (Lsyl anlr anrr))))
		# Every other run of `j` steps from the start
		(theorem F r34b_other ((L D class) (c0 w0 p r bit set) (bound te n wn m c h a d tr j w m2 c2 q s w2 o set))
			(string-append "r34b_mid L D c0 w0 p r bit te n wn m c h a d /\\ ((m2 = p4c_image L D /\\ a64_cfg p r m2 tr c2) /\\ foldVal c2 p4c_step j w) -> " r34b-body)
			(let* ((g (λ (x) `(Lsyl ,x (Lsyl anll anl))))
					(base2 '(iand (Lsyl anll (Lsyl anll anll)) (Lsyl anl anr)))
					(fold2 '(Lsyl anr anr)) (heq '(Lsyl anlr anll))
					(nh `(mpbird (Lsyl bNatCong ,heq) (La1i ,(bkM-nat 50))))
					(jk `(mpbid (Lsyl ordLtCongR (Lsyl ,heq anl)) anr))
					(pos
						`(Lsyl r34b_early @ iand
							(Lmpd (La1i ,(bkM-lt 50 256)) (Lmpd ,jk (Lsyl ordTrans (Lsyl (Lsyl indNatCv xi_foldFin) (Lsyl ,fold2 anl)))))
							(Lmpd ,jk (Lmpd (Lsyl ,fold2 anl) (Lsyl r34b_boot1 (Lsyl ,base2 anl))))))
					(sp2 '(Lsyl anr anl))
					(dies
						`(exp @ Lmpd (Lmpd (Lsyl anr (Lsyl anrr ,sp2)) (Lsyl (Lsyl eal eal) anr)) @ exp @ Lsyl r34b_early @ iand
							(mpbird (Lsyl word_ltCongL (mEqTrd (Lsyl anrl (Lsyl ,sp2 anl)) (Lsyl Taddeq1 (Lsyl ,(g heq) anl))))
								(Lmpd (Lsyl anl anr) (Lsyl r34b_late (Lsyl indNatCv (Lsyl anl (Lsyl ,sp2 anl))))))
							(Lsyl anr anr)))
					(pair
						`(iand
							(iand (iand ,(g '(Lsyl anrr (Lsyl anll anll))) ,(g '(Lsyl r34b_midCalms anl)))
								(sylc r34b_tie ,(g '(Lsyl r34b_midAt0 anl)) anr))
							(iand (iand ,(g '(Lsyl anr (Lsyl anrr (Lsyl anr anl)))) ,(g '(Lsyl anrr anll)))
								(iand (Lsyl anr (Lsyl anrr ,sp2)) (iand ,(g '(Lsyl anl (Lsyl anr anl))) (Lsyl anl ,sp2))))))
					(both
						`(exp @ Lsyl r34b_pairBody @ iand ,pair
							(iand (iand ,(g nh) ,(g '(Lsyl anrl (Lsyl anr anl)))) (Lsyl anrl ,sp2))))
					(neg
						`(Lmpd (Lmpd anr (Lmpd (Lsyl ,fold2 anl) (Lsyl nl_split (Lsyl ,nh anl)))) @ !! opsElim b @ !! opsElim e @ exp @
							Lmpd (Lmpd (Lsyl ,heq anll) (Lmpd (Lsyl anl (Lsyl anrr anr)) (Lsyl r34b_boot2 (Lsyl ,base2 anll)))) @
							eord ,both ,dies)))
				`(casesda ,pos ,neg)))
		(theorem F r34b_midDue ((L D class) (c0 w0 p r bit set) (bound te n wn m c h a d set))
			#"r34b_mid L D c0 w0 p r bit te n wn m c h a d -> r34b_due (p4c_image L D) p r bit n"
			'(!! iald tr @ !! iald j @ !! iald w @ a1d @ !! opsElim m2 @ !! opsElim c2 @ exp (!! r34b_other _ _ _ _ _ _ _ _ _ _ _ _ _ aux1 aux2 aux3 aux4)))
		(theorem F r34b_knownMust ((L D class) (c0 w0 p r bit set) (bound te n wn m c h set))
			#"r34b_known L D c0 w0 p r bit te n wn m c h -> r34b_must (p4c_image L D) p r bit"
			(let* ((base '(Lsyl anl anll)) (meq `(Lsyl anrl ,base)) (cfg `(Lsyl anrr ,base)))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					`(iand (Lsyl (!! iex m) ,meq) @ Lsyl (!! iex n) @ iand
						(iand (Lsyl (Lsyl indNatCv xi_foldFin) anrl)
							(Lsyl (!! iex te) @ Lsyl (!! iex wn) @ iand
								(iand (Lsyl anrr anll) (Lsyl (!! iex m) @ Lsyl (!! iex c) @ iand (iand ,meq ,cfg) anrl))
								anrr))
						(Lmpd r34b_kSplit @ !! opsElim a @ !! opsElim d @ exp r34b_midDue)))))
		(theorem F r34b_fromRun ((L D class) (c0 w0 p r bit set))
			#"p4c_ok L D -> p4c_init L D c0 w0 -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> p4t_nativeExit (p4c_image L D) p r bit -> r34b_must (p4c_image L D) p r bit"
			(let* ((g0 (λ (x) `(Lsyl ,x an4l))) (g1 (λ (x) `(Lsyl ,x anll))) (g2 (λ (x) `(Lsyl ,x anl)))
					(tt `(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl mZeroBridge ,(g1 '(Lsyl anrr (Lsyl anl anr))))
						(opsSym (Lsyl mZeroBridge ,(g1 '(Lsyl anrl anl)))))))
					(exits
						`(Lsyl (!! iex q) @ Lsyl (!! iex s) @ Lsyl (!! iex mx) @ iand
							(mpbid (Lsyl bkM_cfgT ,tt) ,(g1 '(Lsyl anrl (Lsyl anl anr)))) ,(g1 '(Lsyl anr anr))))
					(base
						`(iand (iand (iand ,(g0 'an4l) ,(g0 'anllr)) ,(g0 'anlr)) (iand ,(g2 '(Lsyl anll anr)) ,(g2 '(Lsyl anlr anr)))))
					(known
						`(iand
							(iand (iand ,base (iand ,(g0 '(Lsyl anr an3l)) ,(g1 '(Lsyl anrl anl)))) (Lsyl anr anr))
							(iand ,(g2 '(Lsyl anr anr)) ,exits))))
				`(exp @ exp @ exp @ exp @ Lmpd anr @ !! opsElim te @ exp @ Lmpd (Lsyl anr anr) @ !! opsElim n @ !! opsElim wn @
					!! opsElim q @ !! opsElim s @ !! opsElim mx @ !! opsElim t @ exp @ Lmpd (Lsyl anll anr) @ !! opsElim m0 @
					!! opsElim c @ exp @ !! opsUseNat h (La1i ,(bkM-nat 50)) @ Lsyl r34b_knownMust ,known)))
		(theorem F r34b_okOf ((M Args B K class)) #"r34b_input M Args B K -> p4c_ok (r34_blocks M) (r34_data M Args B K)"
			'(Lsyl anl @ Lsyl (bi1i p4c_okIff) @ Lsyl anl @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lmpd (Lsyl anr an3l) @ Lsyl r34_acceptR an4l))
		(theorem F r34b_initOf ((M Args B K class) (bound c w set))
			#"r34b_input M Args B K -> E. c E. w p4c_init (r34_blocks M) (r34_data M Args B K) c w"
			'(Lsyl (!! eximi c @ !! eximi w @ Lsyl anl anl) @ Lmpd (Lsyl fg_roomB64 (Lsyl anr an3l)) @ Lmpd (Lsyl r34_expNat anlr) @
				Lmpd (Lsyl r34_arity an4l) @ Lmpd anllr @ Lsyl r34_start an4l))

		(theorem F pub r34b_mustIff ((M Args B K class) (p r bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> (r34b_srcExit M B Args bit <-> r34b_must (r34b_y M Args B K) p r bit)"
			(proof
				(native #"r34b_input M Args B K /\ r34b_cap M B K /\ a64_start (r34b_y M Args B K) p /\ x_state (r34b_y M Args B K) p r -> (r34b_srcExit M B Args bit <-> p4t_nativeExit (r34b_y M Args B K) p r bit)"
					(imp @ imp @ imp r34b_terminates))
				(exp @ exp @ exp @ ibid (exp (Lmpd (mpbid (anwl native) anr)
					(Lmpd (Lsyl r34b_initOf (Lsyl an3l anl)) @ !! opsElim c0 @ !! opsElim w0 @ exp @ Lmpd (Lsyl anr anll) @
						Lmpd (Lsyl anlr anll) @ Lmpd anr @ Lsyl r34b_fromRun (Lsyl r34b_okOf (Lsyl an3l anll))))) (syl5 r34b_mustRun (bi2d native)))))
		(theorem F pub r34b_noNewLoop ((M Args B K class) (p r bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> r34b_srcExit M B Args bit -> r34b_must (r34b_y M Args B K) p r bit"
			'(exp @ exp @ exp @ bi1d (imp @ imp @ imp r34b_mustIff)))
		(theorem F pub r34b_noNewLoopE ((M Args B K class) (p r set) (bound bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> E. bit r34b_srcExit M B Args bit -> E. bit r34b_must (r34b_y M Args B K) p r bit"
			'(exp @ exp @ exp @ eximd @ imp @ imp @ imp r34b_noNewLoop))))
