(define-library (SX cmd st compile)
	(import (owl toplevel) (SX cc top compile))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit SX cc full top compile)
				(cons 'prefix "c_")
				(cons 'program sx-top-compile)
				(cons 'fn 'r34-compile)
				(cons 'code r34-compile)
				'(mode value)
				'(options (auto))))))
