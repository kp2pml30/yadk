# The compiler of bootstrap/sx-compiler/src/sx/verified.scm with the backend that uses registers, backend/amd64-baseline

(define-library (elab tests sx-text regs)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (frontend sx text read)
		(frontend sx text program) (frontend sx baseline stack) (backend object lower) (backend amd64-baseline image))
	(export sx-top-regs bl-main)
	(begin
		(define-sx sx-top-regs (sx-text-read sx-text-program sx-stack sx-object-lower sx-bl-image)
			(define-type Result (or ('ok (List Nat)) 'err))
			(define-fn (bl-main (text (List Nat))) Result
				(match (rd-text text)
					(('Some d)
						(match (ex-program d)
							(('Some p)
								(match (sk-compile p)
									(('Some os)
										(match (ol-program os)
											(('Some bs) (match (bl-image bs) (('Some elf) `(ok ,elf)) ('None 'err)))
											('None 'err)))
									('None 'err)))
							('None 'err)))
					('None 'err))))))
