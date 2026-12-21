# The source check as a command of `ya-prove sx`: `p4c-src-cv L D` (bootstrap/sx-compiler/src/bk/src), R3.1.3's `p4c_src` but
# `ir_valid` at the code values' equality, exported under bootstrap/sx-compiler/export/bk/src with prefix ""; IN has the blocks L and
# the data D, as work/SX/cmd/yair.scm writes them
(define-library (SX cmd src)
	(import (owl toplevel) (bootstrap sx-compiler src bk src))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx-compiler export bk src)
				(cons 'prefix "")
				(cons 'program sx-cc-bk-src)
				(cons 'fn 'p4c-src-cv)
				(cons 'code p4c-src-cv)
				'(mode value)
				'(options (auto))))))
