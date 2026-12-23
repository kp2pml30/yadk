# The SX compiler that is to be verified: the octets of a program's text to those of an ELF, whose stdin and stdout are the
# input and the output of the function `main`. The passes: frontend/sx/text, frontend/sx/baseline/stack.scm,
# backend/object/lower.scm, backend/amd64-bootstrap

(define-library (bootstrap sx-compiler src sx verified)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (frontend sx text read)
		(frontend sx text program) (frontend sx baseline stack) (backend object lower) (backend amd64-bootstrap image))
	(export sx-top-verified sxv-main)
	(begin
		(define-sx sx-top-verified (sx-text-read sx-text-program sx-stack sx-object-lower sx-ab-image)
			# the constructors of `Out` in the other compilers of this directory, whose exports have that name
			(define-type Result (or ('ok (List Nat)) 'err))
			(define-fn (sxv-main (text (List Nat))) Result
				(match (rd-text text)
					(('Some d)
						(match (ex-program d)
							(('Some p)
								(match (sk-compile p)
									(('Some os)
										(match (ol-program os)
											(('Some bs) (match (ab-image bs) (('Some elf) `(ok ,elf)) ('None 'err)))
											('None 'err)))
									('None 'err)))
							('None 'err)))
					('None 'err))))))
