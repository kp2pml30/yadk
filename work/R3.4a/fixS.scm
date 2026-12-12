# Transpiled once from R3.4a/fixS.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixS)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 a64 model) F) R3.2.3/a64/model:)
		(prefix (only (R3.2.2 stage R2.1.1 entry) F) R3.2.2/stage/R2.1.1/entry:))
	(export F)
	(begin
		(define F (unit "R3.4a/fixS"))
		(import-unit F R3.2.3/a64/model:F)
		(import-unit F R3.2.2/stage/R2.1.1/entry:F)
		(theorem F pub r34f_entryState ((Y class)) #"a64_start Y x_entry -> x_state Y x_entry mz"
			(fresh '(iand (iand (Lsyl an3l anl) (La1i x_entryWord)) (La1i (!! entryZeroRegs j)))))))
