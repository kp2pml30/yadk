(define-library (R3.1.3 top e2e)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top accept) F) R3.1.3/top/accept:)
		(prefix (only (R3.1.3 top dataW) F) R3.1.3/top/dataW:)
		(prefix (only (R3.1.3 top deepP) F) R3.1.3/top/deepP:)
		(prefix (only (R3.1.3 top imms) F) R3.1.3/top/imms:)
		(prefix (only (R3.1.3 stage R3.1.2 fg progCong) F) R3.1.3/stage/R3.1.2/fg/progCong:))
	(export F r34p)
	(begin
		(define F (unit "R3.1.3/top/e2e"))
		(import-unit F R3.1.3/top/accept:F)
		(import-unit F R3.1.3/top/dataW:F)
		(import-unit F R3.1.3/top/deepP:F)
		(import-unit F R3.1.3/top/imms:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/progCong:F)
		(define (r34p n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (r34p (- n 1) i) 'anl)))
		# An exiting outcome of a safe configuration is no error, and its bit is 0 or 1
		(def F local xe_bitExit ((X class) (o set) (dummy r set)) wff #"E. r (wNum word_V c1 X r /\ yX o r)")
		(theorem F xe_safeU ((Pc D class) (c set) (bound d o set))
			#"ySafeAt Pc D c -> yReach Pc c d -> yRun Pc d o -> ~ yU o"
			'(exp @ exp @ mtd (Lmpd (Lsyl anr anl) (Lsyl (!! eal d) (Lsyl anl anl)))
				(exp @ orld @ orrd @ Lsyl (!! iex o) @ iand (Lsyl anr anl) anr)))
		(theorem F xe_exI ((X class) (o bit set)) #"wNum word_V c1 X bit /\ yX o bit -> xe_bitExit X o"
			'(Lmpd (La1i (! xi_cp bit r)) @ !! eximd r @ exp @ mpbird
				(aneqd (Lsyl bkM_wNumR anr) (Lsyl bkM_yX anr)) anl))
		(theorem F xe_exit ((o bit set))
			#"~ yU o -> yExit word_V o bit -> (bit = mz /\ xe_bitExit cz o) \/ (bit = u1 /\ xe_bitExit c1 o)"
			'(Lcom12 @ Lsyl
				(eori (Lcom12 absurd) @ a1d @ imp @ eori
					(exp @ orrd @ iand
						(mEqTrd (Lsyl anr (Lsyl (bi1i word_Num1) anl)) (La1i (Teqcom bkM_u1c1))) xe_exI)
					(exp @ orld @ iand
						(mEqTrd (Lsyl anr (Lsyl (bi1i word_Num1) anl)) (La1i (Teqcom bkM_mzcz))) xe_exI))
				exit_onlyBit))
		(theorem F r34e_reach ((P P2 class) (c d set))
			#"P = P2 -> yReach (ir_machine word_V P) c d -> yReach (ir_machine word_V P2) c d"
			'(bi1d @ Lsyl fev_reachP fgx_machP))
		(theorem F r34e_run ((P P2 class) (c o set))
			#"P = P2 -> yRun (ir_machine word_V P) c o -> yRun (ir_machine word_V P2) c o"
			'(bi1d @ Lsyl fev_runP fgx_machP))
		# One exiting YAIR run from `c0` of `bk_prog L = fe_prog M`, where the frontend simulation holds
		(theorem F pub r34e_one ((M B Args L class) (c0 bit set) (bound c o k set))
			#"fe_simAll word_V M (fe_prog M) B Args c0 -> bk_prog L = fe_prog M -> (yReach (ir_machine word_V (bk_prog L)) c0 c /\ yRun (ir_machine word_V (bk_prog L)) c o) /\ yExit word_V o bit -> (yReach (ir_machine word_V (fe_prog M)) c0 c /\ yRun (ir_machine word_V (fe_prog M)) c o /\ yExit word_V o bit) /\ ((bit = mz /\ E. k (fe_res M k c /\ fe_wRet M B Args k)) \/ (bit = u1 /\ fe_wTrap M B Args))"
			(mm1-proof
				(let*
					((REACH '(sylc r34e_reach anlr (Lsyl anl (Lsyl anl anr))))
						(RUN '(sylc r34e_run anlr (Lsyl anr (Lsyl anl anr))))
						(NU (list 'Lmpd RUN (list 'Lmpd REACH '(Lsyl xe_safeU (Lsyl anl anll)))))
						(EX (list 'sylc 'xe_exit NU '(Lsyl anr anr)))
						(CONJ
							(list 'Lmpd RUN
								(list 'Lmpd REACH '(Lsyl (!! eal o) (Lsyl (!! eal c) (Lsyl anr anll))))))
						(H1
							(list 'exp
								(list 'orld (list 'iand '(Lsyl anl anr) (list 'Lmpd '(Lsyl anr anr) (list 'Lsyl 'anr (list 'Lsyl CONJ 'anl)))))))
						(H2
							(list 'exp
								(list 'orrd (list 'iand '(Lsyl anl anr) (list 'Lmpd '(Lsyl anr anr) (list 'Lsyl 'anl (list 'Lsyl CONJ 'anl))))))))
					(with-dummies (aux1 aux2 aux3 aux4)
						(list 'exp
							(list 'exp
								(list 'iand (list 'iand (list 'iand REACH RUN) '(Lsyl anr anr)) (list 'Lmpd EX (list 'eord H1 H2)))))))))
		# Composition at one start `c0`: a YAIR exit of `bk_prog L = fe_prog M` from a start where the frontend simulation holds
		# is safe and is an outcome of WASM: bit 0 a return with results `k` held at the exiting configuration, bit 1 a trap
		(theorem F pub r34e_fin ((M B Args L class) (c0 tr bit set) (bound c o k set))
			#"fe_simAll word_V M (fe_prog M) B Args c0 -> bk_prog L = fe_prog M -> zEmpty tr /\ E. c E. o ((yReach (ir_machine word_V (bk_prog L)) c0 c /\ yRun (ir_machine word_V (bk_prog L)) c o) /\ yExit word_V o bit) -> ySafeAt (ir_machine word_V (fe_prog M)) (ir_dom (fe_prog M)) c0 /\ E. c E. o ((yReach (ir_machine word_V (fe_prog M)) c0 c /\ yRun (ir_machine word_V (fe_prog M)) c o /\ yExit word_V o bit) /\ ((bit = mz /\ E. k (fe_res M k c /\ fe_wRet M B Args k)) \/ (bit = u1 /\ fe_wTrap M B Args)))"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ exp @ iand (Lsyl anl (Lsyl anl anl))
					(Lmpd (Lsyl anr anr) @ Lsyl (!! eximd c @ !! eximd o @ imp r34e_one) anl))))
		# Forget the exiting configuration
		(theorem F r34e_out ((M B Args class) (c bit set) (bound k set))
			#"(bit = mz /\ E. k (fe_res M k c /\ fe_wRet M B Args k)) \/ (bit = u1 /\ fe_wTrap M B Args) -> (bit = mz /\ E. k fe_wRet M B Args k) \/ (bit = u1 /\ fe_wTrap M B Args)"
			'(orim1 @ anim2 @ !! eximi k anr))))
