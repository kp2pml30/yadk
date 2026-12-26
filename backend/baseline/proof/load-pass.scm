# `row-load-names`: a turn, and the end of the list
(define-library (backend baseline proof load-pass)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof passes) pass num-of plus)
		(prefix (only (backend baseline proof passes) F) backend/baseline/proof/passes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/load-pass"))
		(import-unit F backend/baseline/proof/passes:F)
		(define F (pass F 'blr_loadTurn "row-load-names" "op-load-names" #true '(0 0 0 Dv Vv) '((Dv . name) (Vv . number)) #false '()
			(list (list "op-load-names" 0 0 0 0 'Dv (plus 1 'Vv)) (list "op-get" 0 (plus 3 'Vv) 1 'Dv 0 0) (num-of 'Dv 'Vv))))
		(define F (pass F 'blr_loadDone "row-load-names" "op-load-names" #false '(0 0 0 Dv Vv) '((Dv . name) (Vv . number)) #false '() '()))
	))
