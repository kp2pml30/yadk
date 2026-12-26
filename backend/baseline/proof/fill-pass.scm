# `row-fill`: a turn, and the end of the list
(define-library (backend baseline proof fill-pass)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof passes) pass num-of plus)
		(prefix (only (backend baseline proof passes) F) backend/baseline/proof/passes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/fill-pass"))
		(import-unit F backend/baseline/proof/passes:F)
		(define F (pass F 'blr_fillTurn "row-fill" "op-fill" #true '(0 0 0 Dv Vv) '((Dv . name) (Vv . number)) 'name '("row-fill+116")
			(list (list "op-fill" 0 0 0 0 'Dv (plus 1 'Vv)) (list "op-set" 0 0 1 'Dv (plus 3 'Wv) 0) (num-of 'Dv 'Vv))))
		(define F (pass F 'blr_fillDone "row-fill" "op-fill" #false '(0 0 0 Dv Vv) '((Dv . name) (Vv . number)) #false '() '()))
	))
