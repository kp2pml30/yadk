# The passes of the verified SX compiler: (bootstrap sx pipeline) makes src/sx/verified.scm and the theorem of top/verified.scm
(define-library (bootstrap sx-compiler passes)
	(import (owl toplevel) (bootstrap sx pipeline pass) (model yair languages) (frontend sx text pass)
		(only (frontend sx text read) sx-text-read) (only (frontend sx text program) sx-text-program)
		(only (frontend sx baseline stack) sx-stack) (backend object pass) (backend amd64-baseline pass))
	(export sx-verified)
	(begin
		(define sx (language (λ (p) (s "sxm_traces (srd_prog " p ")")) '(Lsyl congr_sxm_traces sxb_spEq)))
		(define sx-text
			(front sx
				(readings "ex_program" "sx_Some" (λ (what) `(Lsyl anr (Lmpd ,(what 'eq) (sylc (!! sxt_readerSound d) ,(what 'octets) ,(what 'eq 'rd-text))))))
				(step '(frontend sx text read) 'sx-text-read sx-text-read 'rd-text '(Some d) '(None))
				(step '(frontend sx text program) 'sx-text-program sx-text-program 'ex-program '(Some p) '(None))))
		(define sx-baseline
			(pass sx object (step '(frontend sx baseline stack) 'sx-stack sx-stack 'sk-compile '(Some os) '(None))
				(λ (what) `(Lsyl sks_correct (iand ,(what 'in) ,(what 'eq))))))

		(define sx-verified
			(compiler '(bootstrap sx-compiler src sx verified) 'sx-top-verified 'sxv-main 'Result
				"each step refuses with the same 'err: export/yair.mm0 defines ok and err for all compilers here, err without a field"
				(list sx-text 'err 'err) (list sx-baseline 'err) (list object-lower 'err) (list amd64-baseline 'err)))))
