# The row `shift-by` for `lshr-by`, by shiftrows.scm
(define-library (backend baseline proof lshrbyrow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof shiftrows) add-shift)
		(prefix (only (backend baseline proof shiftrows) F) backend/baseline/proof/shiftrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lshrbyrow"))
		(import-unit F backend/baseline/proof/shiftrows:F)
		(define F (add-shift F "LshrBy" "lshr-by"))
))
