# The octets of a text to those of an ELF. Written by `bootstrap/sx/pipeline/sources.scm --write`, not by hand,
# from bootstrap/sx-compiler/passes.scm

(define-library (bootstrap sx-compiler src sx verified)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base)
		(frontend sx text read)
		(frontend sx text program)
		(frontend sx baseline stack)
		(backend object lower)
		(backend amd64-baseline image))
	(export sx-top-verified sxv-main)
	(begin
		(define-sx sx-top-verified (sx-text-read sx-text-program sx-stack sx-object-lower sx-bl-image)
			# each step refuses with the same 'err: export/yair.mm0 defines ok and err for all compilers here, err without a field
			(define-type Result (or ('ok (List Nat)) 'err))
			(define-fn (sxv-main (text (List Nat))) Result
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
