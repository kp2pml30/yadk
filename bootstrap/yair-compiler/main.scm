# The octets of a text to those of an ELF. Written by `bootstrap/sx/pipeline/sources.scm --write`, not by hand,
# from bootstrap/yair-compiler/passes.scm

(define-library (bootstrap yair-compiler main)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base)
		(frontend sx text read)
		(frontend yair text program)
		(frontend yair text check)
		(bootstrap yair-compiler bottom)
		(backend amd64-bootstrap image))
	(export sx-yair-compiler yc-main)
	(begin
		(define-sx sx-yair-compiler (sx-text-read sx-yair-program sx-yair-check sx-yair-lower sx-ab-image)
			# refused by the reader of datums, by that of programs, by the check of types, by the lowering of objects, by the backend
			(define-type YcOut
				(or ('ok (List Nat)) 'ycText ('ycProgram YWhy Datum) ('ycCheck YkWhy (List Nat)) 'ycLower 'ycImage))
			(define-fn (yc-main (text (List Nat))) YcOut
				(match (rd-text text)
					(('Some d)
						(match (yr-program d)
							(('yIs p)
								(match (yk-program p)
									('ykOk
										(match (yc-lower p)
											(('Some b) (match (ab-image b) (('Some elf) `(ok ,elf)) ('None 'ycImage)))
											('None 'ycLower)))
									(('ykNo v at) `(ycCheck ,v ,at))))
							(('yNo w a) `(ycProgram ,w ,a))))
					('None 'ycText))))))
