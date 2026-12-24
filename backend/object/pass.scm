# The lowering of objects as a pass
(define-library (backend object pass)
	(import (owl toplevel) (bootstrap sx pipeline pass) (model yair languages) (only (backend object lower) sx-object-lower))
	(export object-lower)
	(begin
		(define object-lower
			(pass object bottom (step '(backend object lower) 'sx-object-lower sx-object-lower 'ol-program '(Some bs) '(None))
				(λ (what) `(Lsyl anr (sylc obl_lower ,(what 'in) ,(what 'eq))))))))
