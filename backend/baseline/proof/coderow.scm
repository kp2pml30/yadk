# The row `to-code`, by copyrows.scm. Tc are the types of the code
(define-library (backend baseline proof coderow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof copyrows) add-copy)
		(prefix (only (backend baseline proof copyrows) F) backend/baseline/proof/copyrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/coderow"))
		(import-unit F backend/baseline/proof/copyrows:F)
		(define F (add-copy F "Code" "to-code" '(Tc) '() 0))
))
