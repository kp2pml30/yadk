# The row `mmap`, by iorows.scm
(define-library (backend baseline proof mmaprow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof iorows) add-mmap)
		(prefix (only (backend baseline proof iorows) F) backend/baseline/proof/iorows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/mmaprow"))
		(import-unit F backend/baseline/proof/iorows:F)
		(define F (add-mmap F))
))
