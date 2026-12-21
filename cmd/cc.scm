# The compiler command of `ya-prove sx`: `r34-compile M Args B K` (bootstrap/sx-compiler/src/top), exported under bootstrap/sx-compiler/export with
# prefix c_; the ELF's octets of its ('ok L); IN has the module, Args (a Seq Nat), B and K
(define-library (cmd cc)
	(import (owl toplevel) (bootstrap sx-compiler src top compile))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx-compiler export top compile)
				(cons 'prefix "c_")
				(cons 'program sx-top-compile)
				(cons 'fn 'r34-compile)
				(cons 'code r34-compile)
				'(mode octets-ok)
				'(options (auto) (slot-templates))))))
