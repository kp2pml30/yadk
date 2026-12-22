# The relation of the simulation of a bottom program by its ELF
(define-library (backend amd64-bootstrap proof rel)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64-bootstrap proof bottom) F) backend/amd64-bootstrap/proof/bottom:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/rel"))
		(import-unit F backend/amd64-bootstrap/proof/bottom:F)
		(def F abp_sCell () class #"mz")
		(def F abp_sConst ((C class)) class #"pr u1 C")
		(def F abp_sAddr ((P C class)) class #"pr u2 (pr P C)")
		(def F abp_sFlag ((J class)) class #"pr (Tb1 u1) J")
		(def F abp_word ((G X V class) (dummy t set)) wff #"E. t yb_at G X t V")
		(def F abp_cell ((X class)) class #"pAdd u10000000 (pMul u8 X)")
		(def F abp_frame ((N A class)) wff
			#"(~ paLT A u400000 /\ paLT A (pAdd u400000 N)) \/ (~ paLT A u10000000 /\ paLT A (pAdd u10000000 u10000))")
		(def F abp_regs ((R G S X class) (dummy c p v j set)) wff
			#"(x_reg R cpu_rbx = pAdd u10000000 u80 /\ x_reg R cpu_rsp = pAdd u10000000 u10000) /\ ((X = mz \/ abp_word G X (x_reg R x_rax)) /\ (S = abp_sCell \/ E. c ((S = abp_sConst c /\ paLT c u80000000) /\ abp_word G mz c) \/ E. p E. c E. v ((S = abp_sAddr p c /\ (~ p = mz /\ paLT c u80000000)) /\ (abp_word G p v /\ abp_word G mz (a64_wrap (pAdd v c)))) \/ E. j ((S = abp_sFlag j /\ (j = cpu_x83 \/ j = cpu_x85)) /\ (abp_word G mz u1 /\ cpu_kept j (x_reg R x_flags) \/ abp_word G mz mz /\ cpu_taken j (x_reg R x_flags)))))")
		(def F abp_cells ((K G S T class) (dummy y t u v set)) wff
			#"A. y A. u A. v (pr y u e. G -> pr y v e. G -> u = v) /\ A. y A. t A. v (yb_at G y t v -> (pr y t e. T /\ paLT y u1000) /\ (y = mz /\ ~ S = abp_sCell \/ mem_raw_loadRel K (abp_cell y) u8 v))")
		(def F abp_mem ((N K M class) (dummy i o p set)) wff
			#"(mem_raw_readable K u10000000 u10000 /\ A. i A. o A. p (bytes_at K i o -> bytes_at K i p -> o = p)) /\ A. i A. o (bytes_at M i o -> bytes_at K i o /\ ~ abp_frame N i)")
		(def F abp_at ((N W C A B Q D class) (dummy r k m g j s x t set)) wff
			#"E. r E. k E. m E. g E. j E. s E. x E. t (((A = elf_state Q r k /\ B = yb_state m g j) /\ (elf_image k N = W /\ (pr j (pr s (pr x (pr t (pr Q D)))) e. C /\ paLT mz D))) /\ (abp_regs r g s x /\ (abp_cells k g s t /\ abp_mem N k m)))")
		(def F abp_pre ((N W C A B Q D class) (dummy r k j e set)) wff
			#"(Q = elf_entry /\ D = u10) /\ E. r E. k E. j E. e (((A = elf_state Q r k /\ B = yb_state mz mz j) /\ (elf_image k N = W /\ pr j (pr abp_sCell (pr mz (pr mz (pr (pAdd Q D) e)))) e. C)) /\ abp_mem N k mz)")
		(def F abp_go ((N Q D class) (dummy x y s h e p r k set)) class
			#"relationClass x y (E. s E. h E. e E. p E. r E. k ((x = pr s h /\ pr s (pr e (elf_state p r k)) e. elf_step N) /\ ((paLT Q p /\ paLT p (pAdd Q D)) /\ (e = mz /\ y = pr (elf_state p r k) h \/ ~ e = mz /\ y = pr (elf_state p r k) (pr e h)))))")
		(def F abp_rel ((P L N W C class) (dummy a b a0 b0 q d h z i w e set)) class
			#"relationClass a b (a = mz /\ b = mz \/ E. a0 E. b0 E. q E. d ((abp_at N W C a0 b0 q d \/ abp_pre N W C a0 b0 q d) /\ E. h E. z E. i E. w ((z = pr a0 mz /\ w = pr a h) /\ (foldVal z (abp_go N q d) i w /\ (h = mz /\ b = b0 \/ E. e (h = pr e mz /\ pr b0 (pr e b) e. yb_step P L))))))")))
