# The row `to-word`, by copyrows.scm
(define-library (backend baseline proof wordrow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof copyrows) add-copy)
		(prefix (only (backend baseline proof copyrows) F) backend/baseline/proof/copyrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/wordrow"))
		(import-unit F backend/baseline/proof/copyrows:F)
		(define F (add-copy F "Word" "to-word" '() '() 64))
))
