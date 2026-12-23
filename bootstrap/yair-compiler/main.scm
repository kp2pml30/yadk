# The YAIR compiler: the octets of a text to those of an ELF. The passes: frontend/sx/text/read.scm, frontend/yair/text,
# backend/amd64-bootstrap

(define-library (bootstrap yair-compiler main)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (frontend sx text read)
		(frontend yair text program) (backend amd64-bootstrap image))
	(export sx-yair-compiler yc-main)
	(begin
		(define-sx sx-yair-compiler (sx-text-read sx-yair-program sx-ab-image)
			# refused: not the text of datums; by the reader of programs; by the backend
			(define-type YcOut (or ('ok (List Nat)) 'ycText ('ycProgram YWhy Datum) 'ycImage))
			(define-fn (yc-main (text (List Nat))) YcOut
				(match (rd-text text)
					(('Some d)
						(match (yr-program d)
							(('yIs p) (match (ab-image p) (('Some elf) `(ok ,elf)) ('None 'ycImage)))
							(('yNo w a) `(ycProgram ,w ,a))))
					('None 'ycText))))))
