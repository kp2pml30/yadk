# The passes of the YAIR compiler: (bootstrap sx pipeline) makes main.scm and the theorem of correct.scm
(define-library (bootstrap yair-compiler passes)
	(import (owl toplevel) (bootstrap sx pipeline pass) (model yair languages) (frontend sx text pass)
		(only (frontend sx text read) sx-text-read) (only (frontend yair text program) sx-yair-program)
		(only (frontend yair text check) sx-yair-check) (only (bootstrap yair-compiler bottom) sx-yair-lower) (backend amd64-bootstrap pass))
	(export yair-compiler)
	(begin
		(define yair (language (λ (p) (s "yt_traces " p)) 'ycl_tracesEq))
		(define yair-text
			(front yair
				(readings "yr_program" "sx_yIs" (λ (what) `(Lsyl anr (Lmpd ,(what 'eq) (sylc (!! yr_readerSound d) ,(what 'octets) ,(what 'eq 'rd-text))))))
				(step '(frontend sx text read) 'sx-text-read sx-text-read 'rd-text '(Some d) '(None))
				(step '(frontend yair text program) 'sx-yair-program sx-yair-program 'yr-program '(yIs p) '(yNo w a))))
		(define yair-check
			(check yair (step '(frontend yair text check) 'sx-yair-check sx-yair-check 'yk-program '(ykOk) '(ykNo v at))))
		(define yair-lower
			(pass yair bottom (step '(bootstrap yair-compiler bottom) 'sx-yair-lower sx-yair-lower 'yc-lower '(Some b) '(None))
				(λ (what) `(Lsyl anr (sylc ycl_lower ,(what 'in) ,(what 'eq))))))

		(define yair-compiler
			(compiler '(bootstrap yair-compiler main) 'sx-yair-compiler 'yc-main 'YcOut
				"refused by the reader of datums, by that of programs, by the check of types, by the lowering of objects, by the backend"
				(list yair-text 'ycText 'ycProgram) (list yair-check 'ycCheck) (list yair-lower 'ycLower) (list amd64-bootstrap 'ycImage)))))
