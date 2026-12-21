(define-library (model linux elf)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model trace) F) model/trace:)
		(prefix (only (model amd64 mem model) F) model/amd64/mem/model:)
		(prefix (only (model yair bottom linux_amd64) F) model/yair/bottom/linux_amd64:)
		(prefix (only (logic seq ops) F) logic/seq/ops:)
		(only (model amd64 mem sem) bkM-nat))
	(export F)
	(begin
		(define F (unit "model/linux/elf"))
		(import-unit F model/trace:F)
		(import-unit F model/amd64/mem/model:F)
		(import-unit F model/yair/bottom/linux_amd64:F)
		(import-unit F logic/seq/ops:F)
		(def F elf_state ((P R K class)) class #"pr P (pr R K)")
		(def F elf_image ((K N class)) class #"bytes_slice K u400000 N")
		(def F elf_quad ((V P R O A J N class)) wff
			#"(a64_low J /\ a64_absOp V P O J) /\ (A = a64_d32 V P /\ N = u8) \/ a64_idxOp V P O /\ ((A = a64_idx R /\ J = x_rax) /\ N = u4)")
		(def F elf_octet ((V P R I A class)) wff
			#"(a64_at V P I u4 /\ a64_at V P (ms I) (Tb0 (Tb1 u2))) /\ A = a64_wrap (pAdd (x_reg R x_rdx) (x_reg R x_rcx))")
		(def F elf_loadOp ((V P R A J W N class)) wff
			#"elf_quad V P R (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) A J N /\ W = u8 \/ (a64_at V P mz x_escape /\ a64_at V P u1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u2))))))) /\ (elf_octet V P R u2 A /\ (J = x_rax /\ (W = u1 /\ N = u4)))")
		(def F elf_storeOp ((V P R A X W N class) (dummy j set)) wff
			#"E. j (elf_quad V P R (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) A j N /\ (X = x_reg R j /\ W = u8)) \/ a64_at V P mz (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) /\ (elf_octet V P R u1 A /\ (paRem (x_reg R x_rax) word_mod8 X /\ (W = u1 /\ N = Tb1 u1)))")
		(def F elf_mem ((K V P R Q S K2 class) (dummy a j w n x set)) wff
			#"E. a E. j E. w E. n E. x (Q = pAdd P n /\ (elf_loadOp V P R a j w n /\ ((mem_raw_loadRel K a w x /\ x_movEffect R S j x) /\ K2 = K) \/ elf_storeOp V P R a x w n /\ (mem_raw_storeRel K a w x K2 /\ S = R)))")
		(def F elf_mmapAsk ((R class)) wff
			#"(x_reg R x_rdi = mz /\ x_reg R x_rdx = Tb1 u1) /\ (x_reg R (Tb0 (Tb1 u2)) = Tb0 (Tb1 u8) /\ x_reg R (Tb1 u4) = mz)")
		(def F elf_syscall ((K R S K2 E class)) wff
			#"x_callEffect R S (x_reg S x_rax) /\ (x_reg R x_rax = mz /\ linux_amd64_readRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) K2 E \/ x_reg R x_rax = u1 /\ (linux_amd64_writeRel K (x_reg R x_rdi) (x_reg R x_rsi) (x_reg R x_rdx) (x_reg S x_rax) E /\ K2 = K) \/ x_reg R x_rax = Tb1 u4 /\ (elf_mmapAsk R /\ (linux_amd64_mmapRel K (x_reg R x_rsi) (x_reg S x_rax) K2 /\ E = mz)))")
		(def F elf_step ((N class) (dummy s t p r k e u v q r2 k2 set)) class
			#"relationClass s t (E. p E. r E. k E. e E. u E. v (((s = elf_state p r k /\ t = pr e u) /\ v = elf_image k N) /\ (E. q E. r2 E. k2 (u = elf_state q r2 k2 /\ (e = mz /\ (a64_ins v p r q r2 v /\ k2 = k \/ elf_mem k v p r q r2 k2) \/ x_trap v p q /\ elf_syscall k r r2 k2 e)) \/ x_sysPrefix v p /\ (x_reg r x_rax = x_exitNr /\ (e = linux_amd64_exitEvent (x_reg r x_rdi) /\ u = mz)))))")
		(def F elf_start ((X class) (dummy s p r set)) class
			#"{s | E. p E. r ((a64_start X p /\ x_state X p r) /\ s = elf_state p r (seq_write mz u400000 X (x_len X)))}")
		(def F elf_traces ((X class)) class #"traces (elf_start X) (elf_step (x_len X))")
		(theorem F pub elf_imageStart ((X class))
			#"x_seq X -> elf_image (seq_write mz u400000 X (x_len X)) (x_len X) = X"
			(let ((at-x `(seq_writeSliceAt (bi1i seq_bytes) (La1i ,(bkM-nat 4194304)))))
				(with-dummies (j) `(!! iald t @ ibid
					(syl5 (bi1i (!! relationBit i b)) @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ sylc bsAtMember
						(Lsyl anl anr) (mpbid (Lsyl ,at-x anl) (Lsyl (bi2i bytes_sliceAt) (Lsyl anr anr))))
					(exp @ seq_incl (Lsyl (bi1i seq_bytes) anl)
						(Lsyl bsAgreesCom (Lsyl (!! iald i @ !! iald b ,at-x) anl)) anr)))))))
