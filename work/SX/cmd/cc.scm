# The compiler command of `ya-prove sx`: `r34-compile M Args B K` (work/SX/cc/top), the ELF's octets of
# its ('ok L); IN has the module, Args (a Seq Nat), B and K
(define-library (SX cmd cc)
	(import (owl toplevel) (SX cc top compile))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit SX cmd cc top)
				(cons 'prefix "")
				(cons 'program sx-top-compile)
				(cons 'fn 'r34-compile)
				(cons 'code r34-compile)
				'(mode octets-ok)
				'(options)))))
