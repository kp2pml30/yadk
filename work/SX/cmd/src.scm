# The source check as a command of `ya-prove sx`: `p4c-src-cv L D` (work/SX/cc/bk/src), R3.1.3's `p4c_src` but
# `ir_valid` at the code values' equality, exported under SX/cc/full/bk/src with prefix ""; IN has the blocks L and
# the data D, as work/SX/cmd/yair.scm writes them
(define-library (SX cmd src)
	(import (owl toplevel) (SX cc bk src))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit SX cc full bk src)
				(cons 'prefix "")
				(cons 'program sx-cc-bk-src)
				(cons 'fn 'p4c-src-cv)
				(cons 'code p4c-src-cv)
				'(mode value)
				'(options (auto))))))
