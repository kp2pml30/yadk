(define-library (model yair bottom elf)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair bottom machine) F) model/yair/bottom/machine:)
		(prefix (only (model linux elf) F) model/linux/elf:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/elf"))
		(import-unit F model/yair/bottom/machine:F)
		(import-unit F model/linux/elf:F)
		(def F yb_elfBackend ((B class) (dummy p x set)) wff
			#"A. p A. x (pr p x e. B -> paLT (x_addr (x_len x)) u80000000 -> refines (elf_traces x) (yb_traces p))")))
