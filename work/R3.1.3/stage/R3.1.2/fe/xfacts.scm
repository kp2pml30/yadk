# Transpiled once from R3.1.3/stage/R3.1.2/fe/xfacts.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fe xfacts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fe valid) F) R3.1.3/fe/valid:)
		(prefix (only (R3.1.3 fe xcompile) F) R3.1.3/fe/xcompile:)
		(prefix (only (R3.1.3 stage R3.1.2 fe xblocks) F) R3.1.3/stage/R3.1.2/fe/xblocks:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fe/xfacts"))
		(import-unit F R3.1.3/fe/valid:F)
		(import-unit F R3.1.3/fe/xcompile:F)
		(import-unit F R3.1.3/stage/R3.1.2/fe/xblocks:F)
		# The written-out example program passes validation
		(theorem F pub fe_xValid () #"ir_valid fe_xProg"
			'(fe_valid fe_xCompile))))
