# The backend as a pass
(define-library (backend amd64-bootstrap pass)
	(import (owl toplevel) (bootstrap sx pipeline pass) (model yair languages) (only (backend amd64-bootstrap image) sx-ab-image))
	(export amd64-bootstrap)
	(begin
		(define amd64-bootstrap
			(pass bottom elf (step '(backend amd64-bootstrap image) 'sx-ab-image sx-ab-image 'ab-image '(Some elf) '(None))
				# sxce_sound B O of (bootstrap sx-compiler top image)
				(λ (what)
					`(Lmpd (iand ,(what 'in) ,(what 'eq)) (Lmpd ,(what 'in-set) (Lsyl (!! sxce_sound b o) ,(what 'out-set)))))))))
