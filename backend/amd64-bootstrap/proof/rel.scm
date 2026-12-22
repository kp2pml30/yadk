# The relation of the simulation of a bottom program by its ELF
(define-library (backend amd64-bootstrap proof rel)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64-bootstrap proof bottom) F) backend/amd64-bootstrap/proof/bottom:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/rel"))
		(import-unit F backend/amd64-bootstrap/proof/bottom:F)
		(def F abp_cell ((X class)) class #"pAdd u10000000 (pMul u8 X)")
		(def F abp_frame ((N A class)) wff
			#"(~ paLT A u400000 /\ paLT A (pAdd u400000 N)) \/ (~ paLT A u10000000 /\ paLT A (pAdd u10000000 u10000))")
		(def F abp_regs ((R class)) wff #"x_reg R cpu_rbx = u10000000 /\ x_reg R cpu_rsp = pAdd u10000000 u10000")
		(def F abp_cells ((K G T class) (dummy y t v set)) wff
			#"A. y A. t A. v (yb_at G y t v -> (pr y t e. T /\ (pNat y /\ paLT y u1000)) /\ mem_raw_loadRel K (abp_cell y) u8 v)")
		(def F abp_mem ((N K M class) (dummy i o p set)) wff
			#"(mem_raw_readable K u10000000 u10000 /\ A. i A. o A. p (bytes_at K i o -> bytes_at K i p -> o = p)) /\ A. i A. o (bytes_at M i o -> bytes_at K i o /\ ~ abp_frame N i)")
		(def F abp_at ((N W C A B Q D class) (dummy r k m g j t set)) wff
			#"E. r E. k E. m E. g E. j E. t (((A = elf_state Q r k /\ B = yb_state m g j) /\ (elf_image k N = W /\ (pr j (pr t (pr Q D)) e. C /\ paLT mz D))) /\ (abp_regs r /\ (abp_cells k g t /\ abp_mem N k m)))")
		(def F abp_pre ((N W C A B Q D class) (dummy r k j e set)) wff
			#"(Q = elf_entry /\ D = Tb0 (Tb1 u2)) /\ E. r E. k E. j E. e (((A = elf_state Q r k /\ B = yb_state mz mz j) /\ (elf_image k N = W /\ pr j (pr mz (pr (pAdd Q D) e)) e. C)) /\ abp_mem N k mz)")
		(def F abp_agree ((N A B class) (dummy p r k m g j set)) wff
			#"E. p E. r E. k E. m E. g E. j ((A = elf_state p r k /\ B = yb_state m g j) /\ abp_mem N k m)")
		(def F abp_rcx ((A class) (dummy p r k set)) wff #"A. p A. r A. k (A = elf_state p r k -> pNat (x_reg r x_rcx))")
		(def F abp_go ((N Q D class) (dummy x y s h e p r k set)) class
			#"relationClass x y (E. s E. h E. e E. p E. r E. k ((x = pr s h /\ pr s (pr e (elf_state p r k)) e. elf_step N) /\ ((paLT Q p /\ paLT p (pAdd Q D)) /\ (e = mz /\ y = pr (elf_state p r k) h \/ ~ e = mz /\ y = pr (elf_state p r k) (pr e h)))))")
		(def F abp_goRun ((N Q D A class) (a h set) (dummy z i w set)) wff
			#"E. z E. i E. w ((z = pr A mz /\ w = pr a h) /\ foldVal z (abp_go N Q D) i w)")
		(def F abp_rel ((P L N W C class) (dummy a b a0 b0 q d h z i w e set)) class
			#"relationClass a b (a = mz /\ b = mz \/ E. a0 E. b0 E. q E. d (((abp_at N W C a0 b0 q d \/ abp_pre N W C a0 b0 q d) /\ abp_rcx a0) /\ E. h E. z E. i E. w ((z = pr a0 mz /\ w = pr a h) /\ (foldVal z (abp_go N q d) i w /\ ((h = mz /\ b = b0 \/ E. e (h = pr e mz /\ pr b0 (pr e b) e. yb_step P L)) /\ abp_agree N a b)))))")))
