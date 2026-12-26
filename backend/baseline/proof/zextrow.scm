# The row `zext`, by copyrows.scm
(define-library (backend baseline proof zextrow)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof aluwalks) width-items)
		(only (backend baseline proof copyrows) add-copy)
		(prefix (only (backend baseline proof copyrows) F) backend/baseline/proof/copyrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/zextrow"))
		(import-unit F backend/baseline/proof/copyrows:F)
		(define F (add-copy F "Zext" "zext" '(Nn) width-items #false))
))
