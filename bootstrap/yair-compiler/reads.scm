# The reader of the SX compiler as a command of `ya-prove sx`, for ./text.sh: `rd-text` on the octets of a text
(define-library (bootstrap yair-compiler reads)
	(import (owl toplevel) (only (frontend sx text read) sx-text-read rd-text) (only (bootstrap sx-compiler fast names) sxf-octets))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx-compiler fast verified)
				(cons 'prefix "")
				(cons 'program sx-text-read)
				(cons 'fn 'rd-text)
				(cons 'code rd-text)
				'(mode value)
				'(facts (sx_isList (abs_byte)))
				(cons 'options (list '(auto) (cons 'intros sxf-octets)))))))
