# The SX compiler for the bottom subset as a command of `ya-prove sx`: `sxc-main` (bootstrap/sx-compiler/src/sx/main), from
# the octets of Core, as cmd/sxelf.sh's INPUT has them, to the ELF's octets of its ('ok L); exported under
# bootstrap/sx-compiler/export/sx/main with prefix "", the backend run by the equations of bootstrap/sx-compiler/fast
(define-library (cmd sxc)
	(import (owl toplevel) (bootstrap sx-compiler src sx main) (only (bootstrap sx-compiler fast names) sxf-options))
	(export cmd)
	(begin
		(define cmd
			(list 'sx-command
				'(unit bootstrap sx-compiler fast run)
				(cons 'prefix "")
				(cons 'program sx-top-main)
				(cons 'fn 'sxc-main)
				(cons 'code sxc-main)
				'(mode octets-ok)
				# the other premise of sxc_mainElf (bootstrap/sx-compiler/top/elf)
				'(facts (sx_isList (sxt_Nat)))
				(cons 'options (cons '(auto) sxf-options))))))
