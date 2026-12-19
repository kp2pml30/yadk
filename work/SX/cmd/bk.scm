# The backend command of `ya-prove sx`: `p4c-compile-cv L D` (work/SX/cc/bk/cv), the backend at the code values'
# equality, exported under SX/cc/full/bk/cv with prefix ""; the ELF's octets of its ('ok L); IN has the blocks L
# and the data D, as work/SX/cmd/yair.scm writes them
(define-library (SX cmd bk)
	(import (owl toplevel) (SX cc bk cv))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit SX cc full bk cv)
				(cons 'prefix "")
				(cons 'program sx-cc-bk-cv)
				(cons 'fn 'p4c-compile-cv)
				(cons 'code p4c-compile-cv)
				'(mode octets-ok)
				'(options (auto))))))
