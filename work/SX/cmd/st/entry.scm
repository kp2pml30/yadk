(define-library (SX cmd st entry)
	(import (owl toplevel) (SX cc fe walk))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit SX cc full fe walk)
				(cons 'prefix "c_")
				(cons 'program sx-fe-walk)
				(cons 'fn 'r34-entry)
				(cons 'code r34-entry)
				'(mode value)
				'(options (auto))))))
