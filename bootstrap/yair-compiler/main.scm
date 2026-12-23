# The YAIR compiler: the octets of a text to those of an ELF. The passes: frontend/sx/text/read.scm, frontend/yair/text,
# backend/object/lower.scm if the program has objects, backend/amd64-bootstrap

(define-library (bootstrap yair-compiler main)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend sx text read) (frontend yair text bottom) (frontend yair text program)
		(frontend yair text check) (backend object lower) (backend amd64-bootstrap image))
	(export sx-yair-compiler yc-main yc-lower)
	(begin
		(define-sx sx-yair-compiler (sx-text-read sx-yair-check sx-object-lower sx-ab-image)
			(define-fn (yc-lower (p (List OBlock))) (Option (List BBlock))
				(match (yt-bottom p) (('Some b) `(Some ,b)) ('None (ol-program p))))
			# refused: not the text of datums; by the reader of programs; by the check of types; by the lowering of objects; by the
			# backend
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
