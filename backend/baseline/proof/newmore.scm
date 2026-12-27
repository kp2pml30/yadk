# The ways of `row-lift-2` and `row-lift-3`
(define-library (backend baseline proof newmore)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend baseline proof objects) nothing lifted bottom-op back-to-it)
		(only (backend baseline proof names) new-name plain-name plain lifted-head some-op load-field up a b c d)
		(prefix (only (backend baseline proof names) F) backend/baseline/proof/names:))
	(export F rows)
	(begin
		(define F (unit "backend/baseline/proof/newmore"))
		(import-unit F backend/baseline/proof/names:F)
		(define made
			(lets
				((F rows (plain F '() 'blr_lift2 lifted-head (list new-name some-op (plain-name 'Bx) (plain-name 'Cx)) "row-lift-2" "row-lift-2+88" 0 0
						(list 'Op 'Fn (lifted 'Ax) (lifted 'Bx) (lifted 'Cx) nothing nothing)
						(append b c) (append bottom-op (append a (append b (append c (list (load-field "n" 'Fn)))))) (list 'Zv 'Fn 0 (up 'Ax) (up 'Bx) (up 'Cx) 0 0)))
					(F rows (plain F rows 'blr_lift3 lifted-head (list new-name some-op (plain-name 'Bx) (plain-name 'Cx) (plain-name 'Dx)) "row-lift-3" "row-lift-3+101" 0 0
						(list 'Op nothing (lifted 'Ax) (lifted 'Bx) (lifted 'Cx) (lifted 'Dx) nothing)
						(append b (append c d)) (cons back-to-it (append bottom-op (append a (append b (append c d))))) (list 'Zv 0 0 (up 'Ax) (up 'Bx) (up 'Cx) (up 'Dx) 0))))
				(cons F rows)))
		(define F (car made))
		(define rows (cdr made))
	))
