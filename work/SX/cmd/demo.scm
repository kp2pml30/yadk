# A command of `ya-prove sx` over the export's test programs (exported by bootstrap/sx/export/test/reuse):
# quarter, x/4 without recursion
(define-library (SX cmd demo)
	(import (owl toplevel) (bootstrap sx export test prog))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx export test reuse)
				(cons 'prefix "")
				(cons 'program sx-export-test)
				(cons 'fn 'quarter)
				(cons 'code quarter)
				'(mode value)
				'(options)))))
