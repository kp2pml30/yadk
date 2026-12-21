# The backend command of `ya-prove sx`: `p4c-compile-cv L D` (bootstrap/sx-compiler/src/bk/cv), the backend at the code values'
# equality, exported under bootstrap/sx-compiler/export/bk/cv with prefix ""; the ELF's octets of its ('ok L); IN has the blocks L
# and the data D, as work/SX/cmd/yair.scm writes them
(define-library (SX cmd bk)
	(import (owl toplevel) (bootstrap sx-compiler src bk cv))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx-compiler export bk cv)
				(cons 'prefix "")
				(cons 'program sx-cc-bk-cv)
				(cons 'fn 'p4c-compile-cv)
				(cons 'code p4c-compile-cv)
				'(mode octets-ok)
				'(options (auto))))))
