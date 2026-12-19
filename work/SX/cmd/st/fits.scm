(define-library (SX cmd st fits)
	(import (owl toplevel) (SX cc fe wasm))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit SX cc full fe walk)
				(cons 'prefix "c_")
				(cons 'program sx-fe-wasm)
				(cons 'fn 'fits)
				(cons 'code fits)
				'(mode value)
				'(options (auto))))))
