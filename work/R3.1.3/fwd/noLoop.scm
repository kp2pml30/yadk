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

		# What `r34b_must` says of a run to its step `n`, and of every state reached in `j` steps
		(def F local r34b_wit ((Y class) (p r bit n set) (dummy tr w q s m set)) wff
			#"E. tr E. w ((zEmpty tr /\ p4c_reach Y p r tr n w) /\ E. q E. s E. m (a64_cfg q s m tr w /\ x_exitStep m q s bit))")
		(def F local r34b_due ((Y class) (p r bit n set) (dummy tr j w q s m w2 o set)) wff
			#"A. tr A. j A. w (pNat j -> p4c_reach Y p r tr j w -> E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) \/ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))))")
		(theorem F r34b_mustDue ((Y class) (p r bit set) (bound y n set))
			#"r34b_must Y p r bit -> E. y y = Y /\ E. n ((pNat n /\ r34b_wit Y p r bit n) /\ r34b_due Y p r bit n)" 'Lid)
		(theorem F r34b_dueAt ((Y class) (p r bit n tr j w set) (bound q s m w2 o set))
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
		(theorem F r34b_witRun ((Y class) (p r bit n set) (bound tr w q s m set)) #"r34b_wit Y p r bit n -> p4t_nativeExit Y p r bit"
			'(!! eex tr @ !! eex w @ Lmpd anr @ !! opsElim q @ !! opsElim s @ !! opsElim m @ exp @ Lsyl r34b_silentExit @ iand
				(iand (Lsyl anll anl) (Lsyl anlr anl)) anr))
		(theorem F pub r34b_mustRun ((Y class) (p r bit set) (bound n set)) #"r34b_must Y p r bit -> p4t_nativeExit Y p r bit"
			'(Lsyl (!! eex n @ Lsyl r34b_witRun @ Lsyl anr anl) (Lsyl anr r34b_mustDue)))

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
		(theorem F r34b_dueStop ((Y class) (p r bit n tr j w q s m t b set) (bound q2 s2 m2 w2 o set))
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
					(Lsyl level (iand (iand an3l (Lsyl anll anr)) (mtand (Lsyl halt (Lsyl anr anll)) (Lsyl anr anr)))))
				(late #"pNat n /\ pNat j /\ (a64_cfg q s m t w /\ x_exitStep m q s b) /\ a64_cfg q2 s2 m2 tr w /\ ((~ paLT n j /\ (j = n -> x_exitStep m2 q2 s2 bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) -> j = n /\ (tr = t /\ bit = b)"
					(iand eq (iand (Lsyl anr (Lsyl anrr (Lsyl same (iand (Lsyl anl (Lsyl anr anll)) anlr))))
						(Lsyl r34b_exitOne (iand (iand anlr (Lmpd eq (Lsyl anlr anr))) (Lsyl anr anll))))))
				(Lmpd at @ !! opsElim q2 @ !! opsElim s2 @ !! opsElim m2 @ exp @ Lmpd (Lsyl anr anr) @ eord
					(exp (Lsyl early (iand (iand (Lsyl anr (Lsyl anr anll)) anr) (Lsyl anl anlr))))
					(exp (Lsyl late (iand (iand (iand (iand (Lsyl anlr anll) (Lsyl r34b_reachNat (Lsyl anl (Lsyl anr anll)))) (Lsyl anr (Lsyl anr anll))) (Lsyl anl anlr)) anr))))))
		(theorem F r34b_witDue ((Y class) (p r b1 b2 n1 n2 set) (bound tr w q s m set))
			#"r34b_wit Y p r b1 n1 -> pNat n2 /\ r34b_due Y p r b2 n2 -> b2 = b1"
			'(!! eex tr @ !! eex w @ exp @ Lmpd (Lsyl anr anl) @ !! opsElim q @ !! opsElim s @ !! opsElim m @ exp @ Lsyl anrr @
				Lsyl r34b_dueStop @ iand (iand (Lsyl anr (Lsyl anr anl)) (Lsyl anl (Lsyl anr anl))) (iand (Lsyl anr (Lsyl anl (Lsyl anl anl))) anr)))
		(theorem F pub r34b_mustBit ((Y class) (p r b1 b2 set) (bound n1 n2 set)) #"r34b_must Y p r b1 -> r34b_must Y p r b2 -> b1 = b2"
			'(exp @ Lmpd (Lsyl anr (Lsyl r34b_mustDue anr)) @ !! opsElim n2 @ exp @ Lmpd (Lsyl anr (Lsyl r34b_mustDue (Lsyl anl anl))) @
				!! opsElim n1 @ exp @ opsSym @ sylc r34b_witDue (Lsyl anlr anr) (iand (Lsyl anll (Lsyl anr anl)) (Lsyl anr (Lsyl anr anl)))))
		(theorem F r34b_runDue ((Y class) (p r bit n tr b2 set) (bound j w q s m t set))
			#"pNat n /\ r34b_due Y p r bit n -> p4c_run Y p r tr b2 -> zEmpty tr /\ bit = b2"
			(let ((st '(Lsyl r34b_dueStop (iand (iand (Lsyl anr anl) (Lsyl anl anl)) (iand (Lsyl anll anr) (iand (Lsyl anl (Lsyl anlr anr)) (Lsyl anr anr)))))))
				`(!! opsElim j @ !! opsElim w @ !! opsElim q @ !! opsElim s @ !! opsElim m @ !! opsElim t @ exp @ iand
					(mpbird (Lsyl emptyCong (Lsyl (bi1i mSetEq) (Lsyl anrl ,st))) (Lsyl anr (Lsyl anlr anr))) (Lsyl anrr ,st))))
		(theorem F pub r34b_mustEvery ((Y class) (p r bit b2 set) (bound tr n set))
			#"r34b_must Y p r bit -> p4c_run Y p r tr b2 -> zEmpty tr /\ bit = b2"
			'(Lsyl (!! eex n (Lsyl r34b_runDue (iand anll anr))) (Lsyl anr r34b_mustDue)))
		(theorem F r34b_dueBound ((Y class) (p r bit n tr j w set) (bound q s m w2 o set))
			#"pNat n /\ r34b_due Y p r bit n /\ p4c_reach Y p r tr j w -> ~ paLT (pAdd n u100) j /\ (E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ x_ud2 m q) \/ x_exitStep m q s bit)) \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))"
			(proof
				(jn #"pNat n /\ r34b_due Y p r bit n /\ p4c_reach Y p r tr j w -> pNat j" (Lsyl r34b_reachNat anr))
				(low #"pNat n /\ pNat j /\ paLT j u100 -> ~ paLT (pAdd n u100) j"
					(mpbid (noteqd (Lsyl word_ltCongL (Daddcom (La1i tu100) anll)))
						(Lmpd (sylc xs_asym anlr anr) (Lmpd anll (La1i (ax_mp tu100 bkS_fgeFs))))))
				(high #"pNat n /\ ~ paLT n j -> ~ paLT (pAdd n u100) j" (Lmpd anr (Lmpd (La1i tu100) (Lsyl bkS_fgeFs anl))))
				(start #"pNat n /\ pNat j /\ (a64_cfg q s m tr w /\ ((paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) \/ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))) /\ (paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) -> ~ paLT (pAdd n u100) j /\ (E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ x_ud2 m q) \/ x_exitStep m q s bit)) \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))"
					(iand (Lsyl low (iand (iand (Lsyl anll anl) (Lsyl anlr anl)) anrl))
						(Lmpd anrr (eord (exp (Lsyl orl (Lsyl (!! iex q) @ Lsyl (!! iex s) @ Lsyl (!! iex m) @ iand (Lsyl anl (Lsyl anr (Lsyl anl anl))) (Lsyl orl (iand (Lsyl anrl anl) anr)))))
							(exp (Lsyl orr anr))))))
				(rest #"pNat n /\ pNat j /\ (a64_cfg q s m tr w /\ ((paLT j u100 /\ (x_ud2 m q \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) \/ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))) /\ ((~ paLT n j /\ (j = n -> x_exitStep m q s bit)) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. p4c_step))) -> ~ paLT (pAdd n u100) j /\ (E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ x_ud2 m q) \/ x_exitStep m q s bit)) \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))"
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
		(theorem F pub r34b_mustBound ((Y class) (p r bit set) (bound n tr j w q s m w2 o k set))
			#"r34b_must Y p r bit -> E. n (pNat n /\ A. tr A. j A. w (p4c_reach Y p r tr j w -> ~ paLT n j /\ (E. q E. s E. m (a64_cfg q s m tr w /\ ((paLT j u100 /\ x_ud2 m q) \/ x_exitStep m q s bit)) \/ E. w2 E. o (zOp w w2 o /\ o e. p4c_step))))"
			'(Lsyl (!! eex k @ !! opsUseNat n (sylc pAddNat anll (La1i tu100)) @ Lsyl (!! iex n) @ iand
					(Lsyl indNatCv (Lsyl anl anr))
					(!! iald tr @ !! iald j @ !! iald w @ exp @ mpbird
						(aneq1d (noteqd (Lsyl word_ltCongL (Lsyl anr (Lsyl anr anl)))))
						(Lsyl r34b_dueBound (iand (iand (Lsyl anll (Lsyl anl anl)) (Lsyl anr (Lsyl anl anl))) anr))))
				(Lsyl anr r34b_mustDue)))

		(theorem F pub r34b_mustIff ((M Args B K class) (p r bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> (r34b_srcExit M B Args bit <-> r34b_must (r34b_y M Args B K) p r bit)"
			(proof
				(native #"r34b_input M Args B K /\ r34b_cap M B K /\ a64_start (r34b_y M Args B K) p /\ x_state (r34b_y M Args B K) p r -> (r34b_srcExit M B Args bit <-> p4t_nativeExit (r34b_y M Args B K) p r bit)"
					(imp @ imp @ imp r34b_terminates))
				(exp @ exp @ exp @ ibid (exp (Lmpd (mpbid (anwl native) anr) (Lsyl r34b_fromRun anl))) (syl5 r34b_mustRun (bi2d native)))))
		(theorem F pub r34b_noNewLoop ((M Args B K class) (p r bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> r34b_srcExit M B Args bit -> r34b_must (r34b_y M Args B K) p r bit"
			'(exp @ exp @ exp @ bi1d (imp @ imp @ imp r34b_mustIff)))
		(theorem F pub r34b_noNewLoopE ((M Args B K class) (p r set) (bound bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> a64_start (r34b_y M Args B K) p -> x_state (r34b_y M Args B K) p r -> E. bit r34b_srcExit M B Args bit -> E. bit r34b_must (r34b_y M Args B K) p r bit"
			'(exp @ exp @ exp @ eximd @ imp @ imp @ imp r34b_noNewLoop))))
