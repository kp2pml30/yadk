# The backend at the code values' equality: its instances (`c_p4c_E__at_cv_eq` ..) without the frontend's walk

(define-library (bootstrap sx-compiler src bk cv)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx-compiler src fe tmpl) (bootstrap sx-compiler src bk image))
	(export sx-cc-bk-cv cv-eq p4c-compile-cv)
	(begin
		(define-sx sx-cc-bk-cv (sx-fe-tmpl sx-cc-bk-image)
			# `=` on code values: the backend's equality parameter
			(define-fn (cv-eq (a CodeVal) (b CodeVal)) Bool (sx-equal? a b))
			(define-fn (p4c-compile-cv (l (IrList (Block CodeVal))) (d (Data CodeVal))) Out
				(c-p4c-compile cv-eq l d)))))
