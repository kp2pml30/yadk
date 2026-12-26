# The row `shift-by` for `shl-by`, by shiftrows.scm
(define-library (backend baseline proof shlbyrow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof shiftrows) add-shift)
		(prefix (only (backend baseline proof shiftrows) F) backend/baseline/proof/shiftrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/shlbyrow"))
		(import-unit F backend/baseline/proof/shiftrows:F)
		(define F (add-shift F "ShlBy" "shl-by"))
))
