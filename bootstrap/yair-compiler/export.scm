# The export of sx-yair-compiler, the YAIR compiler from the octets of a text to those of an ELF
(define-library (bootstrap yair-compiler export)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap yair-compiler main) sx-yair-compiler)
		(prefix (only (frontend sx text export read) F) frontend/sx/text/export/read:)
		(prefix (only (frontend yair text export check) F) frontend/yair/text/export/check:)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:)
		(prefix (only (bootstrap sx-compiler export yair) F) bootstrap/sx-compiler/export/yair:))
	(export F)
	(begin
		(define F (unit "bootstrap/yair-compiler/export"))
		(import-unit F frontend/sx/text/export/read:F)
		(import-unit F frontend/yair/text/export/check:F)
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		# the constructor 'ok, which sx-cc-yair has too
		(import-unit F bootstrap/sx-compiler/export/yair:F)
		(generate F (sx-export sx-yair-compiler "" '()))))
