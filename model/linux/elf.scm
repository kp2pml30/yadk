(define-library (model linux elf)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model trace) F) model/trace:)
		(prefix (only (model amd64 ins) F) model/amd64/ins:)
		(prefix (only (model yair bottom linux_amd64) F) model/yair/bottom/linux_amd64:)
		(prefix (only (logic seq ops) F) logic/seq/ops:)
		(only (model amd64 mem sem) bkM-nat))
	(export F)
	(begin
		(define F (unit "model/linux/elf"))
		(import-unit F model/trace:F)
		(import-unit F model/amd64/ins:F)
		(import-unit F model/yair/bottom/linux_amd64:F)
		(import-unit F logic/seq/ops:F)
		(def F elf_state ((P R K class)) class #"pr P (pr R K)")
		(def F elf_image ((K N class)) class #"bytes_slice K u400000 N")
		(def F elf_mmapAsk ((R class)) wff
			#"(x_reg R x_rdi = mz /\ x_reg R x_rdx = Tb1 u1) /\ (x_reg R cpu_r10 = pAdd u4000 (pAdd u20 u2) /\ x_reg R cpu_r9 = mz)")
		(def F elf_syscall ((K R S K2 E class)) wff
			#"x_callEffect R S (x_reg S x_rax) /\ ((x_reg R x_rax = mz /\ linux_amd64_readRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) K2 E \/ x_reg R x_rax = u1 /\ (linux_amd64_writeRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) E /\ K2 = K) \/ x_reg R x_rax = Tb1 u4 /\ (elf_mmapAsk R /\ (linux_amd64_mmapRel K (x_reg R x_rsi) (x_reg S x_rax) K2 /\ E = mz))) \/ (x_reg R x_rax = linux_amd64_listNr /\ linux_amd64_listRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) K2 E \/ linux_amd64_askRel K (x_reg R x_rax) (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg R cpu_r10) (x_reg S x_rax) E /\ K2 = K))")
		(def F elf_data ((K N class) (dummy i o set)) class #"relationClass i o (bytes_at K i o /\ ~ seq_win u400000 N i)")
		(def F elf_step ((N class) (dummy s t p r k e u v q r2 k2 d set)) class
			#"relationClass s t (E. p E. r E. k E. e E. u E. v (((s = elf_state p r k /\ t = pr e u) /\ v = elf_image k N) /\ (E. q E. r2 E. k2 (u = elf_state q r2 k2 /\ ((e = mz /\ (cpu_ins v p r k q r2 k2 /\ E. d cpu_ins v p r (elf_data k N) q r2 d) \/ x_trap v p q /\ elf_syscall k r r2 k2 e) /\ elf_image k2 N = v)) \/ x_sysPrefix v p /\ (x_reg r x_rax = x_exitNr /\ (e = linux_amd64_exitEvent (x_reg r x_rdi) /\ u = mz)))))")
		(def F elf_entry () class #"pAdd u400000 (pAdd u80 (pAdd u20 u10))")
		(def F elf_header ((X class)) wff
			#"((x_elfIdent X /\ x_elfHalf X u10 = u2) /\ (x_elfMachine X = x_elf3e /\ x_elfWord X (pAdd u10 u4) = u1)) /\ ((x_elfQuad X (pAdd u10 u8) = elf_entry /\ x_elfQuad X u20 = u40) /\ (x_elfQuad X (pAdd u20 u8) = mz /\ x_elfWord X (pAdd u20 u10) = mz)) /\ (((x_elfHalf X (pAdd (pAdd u20 u10) u4) = u40 /\ x_elfHalf X (pAdd (pAdd u20 u10) (Tb0 (Tb1 u1))) = x_elf38) /\ x_elfHalf X x_elf38 = u2) /\ (x_elfHalf X (pAdd x_elf38 u2) = mz /\ (x_elfHalf X (pAdd x_elf38 u4) = mz /\ x_elfHalf X x_elf3e = mz)))")
		(def F elf_segment ((X I F A S Z class)) wff
			#"((x_elfWord X I = u1 /\ x_elfWord X (pAdd I u4) = F) /\ (x_elfQuad X (pAdd I u8) = mz /\ x_elfQuad X (pAdd I u10) = A)) /\ ((x_elfQuad X (pAdd I (pAdd u10 u8)) = A /\ x_elfQuad X (pAdd I u20) = S) /\ (x_elfQuad X (pAdd I (pAdd u20 u8)) = Z /\ x_elfQuad X (pAdd I (pAdd u20 u10)) = u1000))")
		(def F elf_cells () class "u200000")
		(def F elf_codeEnd () class "u80000000")
		(def F elf_file ((X class)) wff
			#"(x_seq X /\ elf_header X) /\ ((elf_segment X x_elf78 (Tb1 u2) u400000 (x_len X) (x_len X) /\ elf_segment X u40 (Tb0 (Tb1 u1)) elf_cells mz u10000) /\ (paLT elf_entry (x_addr (x_len X)) /\ ~ paLT elf_codeEnd (x_addr (x_len X))))")
		(def F elf_memory ((X class)) class #"seq_write (seq_write mz elf_cells (seq_rep mz u10000) u10000) u400000 X (x_len X)")
		(def F elf_start ((X class) (dummy s r set)) class
			#"{s | E. r ((elf_file X /\ x_state X elf_entry r) /\ s = elf_state elf_entry r (elf_memory X))}")
		(def F elf_traces ((X class)) class #"traces (elf_start X) (elf_step (x_len X))")
		(theorem F pub elf_imageStart ((X class))
			#"x_seq X -> elf_image (elf_memory X) (x_len X) = X"
			(let ((at-x `(seq_writeSliceAt (bi1i seq_bytes) (La1i ,(bkM-nat 4194304)))))
				(with-dummies (j) `(!! iald t @ ibid
					(syl5 (bi1i (!! relationBit i b)) @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ sylc bsAtMember
						(Lsyl anl anr) (mpbid (Lsyl ,at-x anl) (Lsyl (bi2i bytes_sliceAt) (Lsyl anr anr))))
					(exp @ seq_incl (Lsyl (bi1i seq_bytes) anl)
						(Lsyl bsAgreesCom (Lsyl (!! iald i @ !! iald b ,at-x) anl)) anr)))))
		(theorem F pub elf_fileLen ((X class))
			#"elf_file X -> pNat (x_len X) /\ ~ paLT elf_codeEnd (pAdd u400000 (x_len X))"
			'(iand (Lsyl bytes_nat (Lsyl anl anl)) (Lsyl anr (Lsyl anr anr))))))
