(define-library (SX cmd st blocks)
	(import (owl toplevel) (SX cc fe walk))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit SX cc full fe walk)
				(cons 'prefix "c_")
				(cons 'program sx-fe-walk)
				(cons 'fn 'r34-blocks)
				(cons 'code r34-blocks)
				'(mode value)
				'(options (auto))))))
