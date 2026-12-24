# The octets of a text to those of an ELF. Written by `bootstrap/sx/pipeline/sources.scm --write`, not by hand,
# from bootstrap/sx-compiler/passes.scm

(define-library (bootstrap sx-compiler src sx verified)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base)
		(frontend sx text read)
		(frontend sx text program)
		(frontend sx baseline stack)
		(backend object lower)
		(backend amd64-bootstrap image))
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
