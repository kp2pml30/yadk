# The row `read`, by iorows.scm
(define-library (backend baseline proof readrow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof iorows) add-transfer)
		(prefix (only (backend baseline proof iorows) F) backend/baseline/proof/iorows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/readrow"))
		(import-unit F backend/baseline/proof/iorows:F)
		(define F (add-transfer F "Read" "read" 0))
))
