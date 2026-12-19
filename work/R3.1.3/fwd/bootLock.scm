# Every run of the loaded image through the startup: it faults on a `ud2`, or reaches block 0 with 1 memory and bank
(define-library (R3.1.3 fwd bootLock)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd det) F) R3.1.3/fwd/det:))
	(export F)
	(begin
		(define F (unit "R3.1.3/fwd/bootLock"))
		(import-unit F R3.1.3/fwd/det:F)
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
		(theorem F bl_boot1 ((L D class) (p r m tr c j w set) (bound q s k w2 set))
			#"p4c_ok L D -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> m = p4c_image L D -> a64_cfg p r m tr c -> foldVal c p4c_step j w -> paLT j bl_steps -> E. q E. s E. k (a64_cfg q s k tr w /\ (x_ud2 k q \/ E. w2 iterEdge w w2 p4c_step))"
			'bl_boot1_open)
		(theorem F bl_boot2 ((L D class) (p r m tr c j w set))
			#"p4c_ok L D -> a64_start (p4c_image L D) p -> x_state (p4c_image L D) p r -> m = p4c_image L D -> a64_cfg p r m tr c -> foldVal c p4c_step j w -> j = bl_steps -> bl_at0 L D r tr w \/ bl_dies tr w"
			'bl_boot2_open)))
