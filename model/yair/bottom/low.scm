(define-library (model yair bottom low)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair bottom machine) F) model/yair/bottom/machine:)
		(prefix (only (model linux regs) F) model/linux/regs:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/low"))
		(import-unit F model/yair/bottom/machine:F)
		(import-unit F model/linux/regs:F)
		(def F yb_low ((L class) (dummy b w set)) wff #"A. b A. w (pr b w e. L -> paLT w u100000000)")
		(def F yb_lowTraces ((P class) (dummy h l set)) class
			#"{h | E. l ((yb_layout P l /\ yb_low l) /\ h ec. traces (yb_start P) (yb_step P l))}")
		(def F yb_lowBackend ((B class) (dummy p x set)) wff
			#"A. p A. x (pr p x e. B -> refines (elf_regTraces x) (yb_lowTraces p))")))
