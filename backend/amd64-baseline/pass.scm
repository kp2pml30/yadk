# The backend as a pass
(define-library (backend amd64-baseline pass)
	(import (owl toplevel) (bootstrap sx pipeline pass) (model yair languages) (only (backend amd64-baseline image) sx-bl-image))
	(export amd64-baseline)
	(begin
		(define amd64-baseline
			(pass bottom elf-regs (step '(backend amd64-baseline image) 'sx-bl-image sx-bl-image 'bl-image '(Some elf) '(None))
				# abl_sound B O of (backend amd64-baseline proof correct)
				(λ (what)
					`(Lmpd (iand ,(what 'in) ,(what 'eq)) (Lmpd ,(what 'in-set) (Lsyl (!! abl_sound b o) ,(what 'out-set)))))))))
