# A compiler stage as a command of `ya-prove sx`: `r34-data M Args B K` (bootstrap/sx-compiler/src/top/data), exported under
# bootstrap/sx-compiler/export with prefix c_; IN has the module, Args (a Seq Nat), B and K
(define-library (cmd data)
	(import (owl toplevel) (bootstrap sx-compiler src top data))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx-compiler export top data)
				(cons 'prefix "c_")
				(cons 'program sx-top-data)
				(cons 'fn 'r34-data)
				(cons 'code r34-data)
				'(mode value)
				'(options (auto))))))
