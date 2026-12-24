# The verified SX compiler as a command of `ya-prove sx`: `sxv-main` (bootstrap/sx-compiler/src/sx/verified), from the
# octets of a program's text to the ELF's octets of its ('ok L); exported under bootstrap/sx-compiler/export/sx/verified
# with prefix "", run over the theorems of bootstrap/sx-compiler/fast too
(define-library (cmd sxv)
	(import (owl toplevel) (bootstrap sx-compiler src sx verified) (only (bootstrap sx-compiler fast names) sxf-octets))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx-compiler fast verified)
				(cons 'prefix "")
				(cons 'program sx-top-verified)
				(cons 'fn 'sxv-main)
				(cons 'code sxv-main)
				'(mode octets-ok)
				# the other premise of sxv_correct (bootstrap/sx-compiler/top/verified)
				'(facts (sx_isList (abs_byte)))
				(cons 'options (list '(auto) '(rules sxf_quadPut) (cons 'intros sxf-octets)))))))
