# Every run of the loaded image through the startup: it faults on a `ud2`, or reaches block 0 with 1 memory and bank
(define-library (R3.1.3 fwd bootLock)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd det) F) R3.1.3/fwd/det:)
		(prefix (only (R3.1.3 fwd boot) F) R3.1.3/fwd/boot:))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/bootLock"))
		(import-unit F R3.1.3/fwd/det:F)
		(import-unit F R3.1.3/fwd/boot:F)
		# The steps of the startup's success path, the entry `mov` included
		(def F local bl_steps () class #"Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))")
		# Registers that the startup leaves as they were
		(def F local bl_kept ((J class)) wff
			#"x_keep J /\ ((~ J = x_rdx /\ ~ J = x_rsi) /\ ((~ J = x_rdi /\ ~ J = x_r9) /\ ~ J = x_r10))")
		(def F local bl_keeps ((r s set) (dummy j set)) wff #"A. j (bl_kept j -> x_reg s j = x_reg r j)")
		# The bank at block 0, from the start bank `r`
		(def F local bl_b0 ((L D class) (r s set)) wff
			#"((((x_reg s x_rax = p4_ma (p4c_total L) D /\ x_reg s x_rcx = mz) /\ (x_reg s x_rdx = x_protRW /\ x_reg s x_rsi = p4_extent (p4c_total L) D)) /\ ((x_reg s x_rdi = p4_ma (p4c_total L) D /\ x_reg s x_r9 = mz) /\ (x_reg s x_r10 = x_mapCommit /\ x_reg s x_r11 = mz))) /\ bl_keeps r s) /\ nl_words s")
		# At block 0's first slot, with the grown memory and that bank
		(def F local bl_at0 ((L D class) (r tr w set) (dummy q s m set)) wff
			#"E. q E. s E. m (a64_cfg q s m tr w /\ ((q = bk_addr p4_k0 /\ x_grown (p4c_image L D) (p4_extent (p4c_total L) D) m) /\ bl_b0 L D r s))")
		# A failed commit: every run from `w` faults or steps on, within 16 steps
		(def F local bl_dies ((tr w set) (dummy i x q s m w2 set)) wff
			#"A. i A. x (foldVal w p4c_step i x -> paLT i u10 /\ E. q E. s E. m (a64_cfg q s m tr x /\ (x_ud2 m q \/ E. w2 iterEdge x w2 p4c_step)))")

		# --Generic steps of the startup: `F` holds at the state at `w`, `H` at the next one; `G` mentions neither
		(define (bl-ups n) (let loop ((n n) (e 'Lid)) (if (= n 0) e (loop (- n 1) `(Lsyl ,e anl)))))
		(define (bl-at n x) `(Lsyl ,x ,(bl-ups n)))
		(theorem F bl_step ((G wff) (tr w w2 set) (bound q s k q2 s2 k2 set) (F (wff q s k)) (H (wff q2 s2 k2))
				(ho #"G /\ (a64_cfg q s k tr w /\ F) -> a64_cfg q2 s2 k2 tr w2 -> p4_ins k q s q2 s2 k2 -> H")
				(he #"G /\ (a64_cfg q s k tr w /\ F) -> p4cX_em k q s tr w2 -> E. q2 E. s2 E. k2 (a64_cfg q2 s2 k2 tr w2 /\ H)"))
			#"G -> E. q E. s E. k (a64_cfg q s k tr w /\ F) -> iterEdge w w2 p4c_step -> E. q2 E. s2 E. k2 (a64_cfg q2 s2 k2 tr w2 /\ H)"
			'(!! opsElim q @ !! opsElim s @ !! opsElim k @ exp @ exp @ Lmpd (sylc p4cX_steps (Lsyl anl (Lsyl anr anl)) anr) @ Lsyl
				(eord (!! eximd q2 @ !! eximd s2 @ !! eximd k2 @ exp @ iand anrl (Lmpd anrr (Lmpd anrl (Lsyl ho anl)))) he) anl))
		(theorem F bl_noEm ((G T wff) (M P R class) (tr w set) (h #"G -> ~ x_sysPrefix M P")) #"G -> p4cX_em M P R tr w -> T"
			'(exp (sylc absurd (Lsyl h anl) (Lsyl nl_emSys anr))))
		(theorem F bl_mm ((G wff) (M P R class) (tr w2 set) (bound q2 s2 k2 set) (H (wff q2 s2 k2))
				(ha #"G -> x_reg R x_rax = x_mmapNr") (hh #"G -> a64_cfg q2 s2 k2 tr w2 -> x_mmapStep M P R q2 s2 k2 -> H"))
			#"G -> p4cX_em M P R tr w2 -> E. q2 E. s2 E. k2 (a64_cfg q2 s2 k2 tr w2 /\ H)"
			'(eord (exp (sylc absurd (Lsyl (!! p4cT_noEmit aux1 aux2 aux3 aux4 aux5 aux6) (Lsyl ha anl)) anr))
				(!! eximd q2 @ !! eximd s2 @ !! eximd k2 @ exp @ iand anrl (Lmpd anrr (Lmpd anrl (Lsyl hh anl))))))
		(theorem F bl_prog ((G wff) (tr w set) (bound q s k w2 set) (F (wff q s k))
				(h #"G /\ (a64_cfg q s k tr w /\ F) -> x_ud2 k q \/ E. w2 iterEdge w w2 p4c_step"))
			#"G -> E. q E. s E. k (a64_cfg q s k tr w /\ F) -> E. q E. s E. k (a64_cfg q s k tr w /\ (x_ud2 k q \/ E. w2 iterEdge w w2 p4c_step))"
			'(!! eximd q @ !! eximd s @ !! eximd k @ exp @ iand anrl h))
		# A step exists; the edge lemmas take bound states, so `aux1`-`aux7` copy the next state, the trace and the state
		(define (bl-go old ins rip regs mem edge)
			(let* ((e (λ (n) (bl-at n 'anr))) (c (λ (x) (bl-at 8 `(Lsyl ,x an3l))))
					(cfg `(mpbird (Lsyl nl_cfgD (iand ,(e 3) (iand ,(e 2) ,(e 1))))
						(mpbid (Lsyl bkM_cfgT (Lsyl (bi1i mSetEq) (opsSym ,(e 4)))) ,(c 'anl))))
					(step `(mpbird (bitrd (,ins ,(e 1) ,(e 3) ,(e 2)) (bitrd (Lsyl ,rip ,(e 7)) (bitrd (Lsyl ,regs ,(e 6)) (Lsyl ,mem ,(e 5)))))
						,(old (c 'anr)))))
				`(exp @ exp @ exp @ exp @ !! opsUse aux1 (Lsyl anr anll) @ !! opsUse aux2 (Lsyl anr anll) @ !! opsUse aux3 (Lsyl anr anll) @
					!! opsUse aux4 (La1i ir_setIsSet) @ !! opsUse aux5 (La1i ir_setIsSet) @ !! opsUse aux6 (La1i ir_setIsSet) @
					!! opsUse aux7 (La1i ir_setIsSet) @ Lmpd (La1i bk_cfgExists) @ !! eximd w2 @ exp @ Lmpd ,step (Lmpd anr (Lsyl ,edge ,cfg)))))
		(theorem F bl_goI ((p r m tr w set) (N S W class) (bound w2 set))
			#"a64_cfg p r m tr w -> a64_ins m p r N S W -> ir_isSet N -> ir_isSet S -> ir_isSet W -> E. w2 iterEdge w w2 p4c_step"
			(bl-go (λ (x) `(Lsyl p4f_old ,x)) 'p4cX_insD 'p4f_insN 'p4f_insS 'p4f_insW 'p4f_edge))
		(theorem F bl_goM ((p r m tr w set) (N S W class) (bound w2 set))
			#"a64_cfg p r m tr w -> x_mmapStep m p r N S W -> ir_isSet N -> ir_isSet S -> ir_isSet W -> E. w2 iterEdge w w2 p4c_step"
			(bl-go (λ (x) x) 'p4cX_mmD 'p4tB_mmN 'p4tB_mmS 'p4tB_mmW 'p4tB_edgeM))
		(theorem F bl_regT ((S T J V class)) #"nl_eq S T -> nl_gp J -> x_reg S J = V -> x_reg T J = V"
			'(exp @ exp @ mEqTrd (opsSym (Lsyl nl_sameGp (iand anll anlr))) anr))
		(theorem F bl_keepsT ((r s t set) (S class) (bound j set))
			#"A. j (bl_kept j -> x_reg S j = x_reg s j) -> nl_eq S t -> bl_keeps r s -> bl_keeps r t"
			(let ((ts '(exp @ exp @ mEqTrd (opsSym (Lmpd (Lsyl anrr (Lsyl anl anr)) anlr)) (Lmpd anr anll)))
					(tr '(exp @ exp @ mEqTrd (Lmpd anr anll) (Lmpd anr anlr))))
				`(exp @ exp @ sylc (al2imi ,tr) (sylc (al2imi ,ts) anll (Lsyl anl anlr)) anr)))
		# Frames over the kept registers
		(theorem F bl_frPut ((R J V class) (bound j set))
			#"A. j (bl_kept j -> ~ j = J) -> A. j (bl_kept j -> x_reg (x_put R J V) j = x_reg R j)"
			'(alimi @ exp @ Lsyl x_putFrame @ Lmpd anr anl))
		(theorem F bl_frTr ((S T U class) (bound j set))
			#"A. j (bl_kept j -> x_reg S j = x_reg T j) -> A. j (bl_kept j -> x_reg T j = x_reg U j) -> A. j (bl_kept j -> x_reg S j = x_reg U j)"
			'(al2imi @ exp @ exp @ mEqTrd (Lmpd anr anll) (Lmpd anr anlr)))
		(theorem F bl_frId ((S class) (bound j set)) #"A. j (bl_kept j -> x_reg S j = x_reg S j)" '(ax_gen (La1i mEqId)))
		(theorem F bl_frCall ((R S Z class) (bound j set)) #"x_callEffect R S Z -> A. j (bl_kept j -> x_reg S j = x_reg R j)"
			'(Lsyl (alimi @ imim1i anl) anr))
		(theorem F bl_kRax ((bound j set)) #"A. j (bl_kept j -> ~ j = x_rax)" '(ax_gen (Lsyl anll anl)))
		(theorem F bl_kRcx ((bound j set)) #"A. j (bl_kept j -> ~ j = x_rcx)" '(ax_gen (Lsyl anlr anl)))
		(theorem F bl_kR11 ((bound j set)) #"A. j (bl_kept j -> ~ j = x_r11)" '(ax_gen (Lsyl anrl anl)))
		(theorem F bl_kFl ((bound j set)) #"A. j (bl_kept j -> ~ j = x_flags)" '(ax_gen (Lsyl anrr anl)))
		(theorem F bl_kRdx ((bound j set)) #"A. j (bl_kept j -> ~ j = x_rdx)" '(ax_gen (Lsyl anll anr)))
		(theorem F bl_kRsi ((bound j set)) #"A. j (bl_kept j -> ~ j = x_rsi)" '(ax_gen (Lsyl anlr anr)))
		(theorem F bl_kRdi ((bound j set)) #"A. j (bl_kept j -> ~ j = x_rdi)" '(ax_gen (Lsyl anll (Lsyl anr anr))))
		(theorem F bl_kR9 ((bound j set)) #"A. j (bl_kept j -> ~ j = x_r9)" '(ax_gen (Lsyl anlr (Lsyl anr anr))))
		(theorem F bl_kR10 ((bound j set)) #"A. j (bl_kept j -> ~ j = x_r10)" '(ax_gen (Lsyl anrr anr)))
		# A call leaves words in every register: rax is `Z`, rcx, r11 and RFLAGS are words, the rest are kept
		(theorem F bl_callP ((R S Z class))
			#"x_callEffect R S Z -> (x_reg S x_rax = Z /\ x_word (x_reg S x_rcx)) /\ (x_word (x_reg S x_r11) /\ x_word (x_reg S x_flags))"
			(with-dummies (aux1) 'anl))
		(theorem F bl_callW ((R S Z class)) #"nl_words R -> x_callEffect R S Z -> x_word Z -> nl_words S"
			(let* ((raw (λ (n p) (bl-at n `(Lsyl ,p (Lsyl anlr anl)))))
					(call (λ (n p) (raw n `(Lsyl ,p bl_callP))))
					(hit (λ (n p) `(mpbird (Lsyl bkK_wordC (Lsyl x_atCong anr)) ,(call n p))))
					(keep `(iand (iand ,(bl-at 3 'anr) ,(bl-at 2 'anr)) (iand ,(bl-at 1 'anr) anr)))
					(rest `(mpbird (Lsyl bkK_wordC (Lmpd ,keep (Lsyl (!! eal aux1) ,(raw 4 'anr))))
						(Lmpd ,(bl-at 4 'anr) (Lsyl (!! eal aux1) ,(bl-at 4 '(Lsyl anll anl)))))))
				`(exp @ exp @ !! iald aux1 @ exp @ casesda
					(mpbird (Lsyl bkK_wordC (mEqTrd (Lsyl x_atCong anr) ,(call 1 'anll))) ,(bl-at 1 '(Lsyl anr anl)))
					(casesda ,(hit 2 'anlr) (casesda ,(hit 3 'anrl) (casesda ,(hit 4 'anrr) ,rest))))))
		(theorem F bl_keeps0 ((r set)) #"bl_keeps r r" '(!! ax_gen aux1 (La1i mEqId)))
		(theorem F bl_boot1 ((L D class) (p r m tr c j w set) (bound q s k w2 set))
			#"p4c_ok L D -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> m = p4c_image L D -> a64_cfg p r m tr c -> foldVal c p4c_step j w -> paLT j bl_steps -> E. q E. s E. k (a64_cfg q s k tr w /\ (x_ud2 k q \/ E. w2 iterEdge w w2 p4c_step))"
			'bl_boot1_open)
		(theorem F bl_boot2 ((L D class) (p r m tr c j w set))
			#"p4c_ok L D -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> m = p4c_image L D -> a64_cfg p r m tr c -> foldVal c p4c_step j w -> j = bl_steps -> bl_at0 L D r tr w \/ bl_dies tr w"
			'bl_boot2_open)))
