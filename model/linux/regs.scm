(define-library (model linux regs)
	(import (owl toplevel)
		(core file)
		(prefix (only (model linux elf) F) model/linux/elf:)
		(prefix (only (model amd64 regs) F) model/amd64/regs:))
	(export F)
	(begin
		(define F (unit "model/linux/regs"))
		(import-unit F model/linux/elf:F)
		(import-unit F model/amd64/regs:F)
		(def F elf_regStep ((N class) (dummy s t p r k e u v q r2 k2 d set)) class
			#"relationClass s t (E. p E. r E. k E. e E. u E. v (((s = elf_state p r k /\ t = pr e u) /\ v = elf_image k N) /\ (E. q E. r2 E. k2 (u = elf_state q r2 k2 /\ ((e = mz /\ ((cpu_ins v p r k q r2 k2 \/ cpu_reg v p r k q r2 k2) /\ E. d (cpu_ins v p r (elf_data k N) q r2 d \/ cpu_reg v p r (elf_data k N) q r2 d)) \/ x_trap v p q /\ elf_syscall k r r2 k2 e) /\ elf_image k2 N = v)) \/ x_sysPrefix v p /\ (x_reg r x_rax = x_exitNr /\ (e = linux_amd64_exitEvent (x_reg r x_rdi) /\ u = mz)))))")
		(def F elf_regTraces ((X class)) class #"traces (elf_start X) (elf_regStep (x_len X))")))
