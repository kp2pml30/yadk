# A compiler stage as a command of `ya-prove sx`: `r34-tabs M Args B K` (bootstrap/sx-compiler/src/top/data), exported under
# bootstrap/sx-compiler/export with prefix c_; IN has the module, Args (a Seq Nat), B and K
(define-library (cmd tabs)
	(import (owl toplevel) (bootstrap sx-compiler src top data))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx-compiler export top data)
				(cons 'prefix "c_")
				(cons 'program sx-top-data)
				(cons 'fn 'r34-tabs)
				(cons 'code r34-tabs)
				'(mode value)
				'(options (auto))))))
