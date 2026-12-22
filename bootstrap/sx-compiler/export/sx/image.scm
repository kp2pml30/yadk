# The export of sx-ab-image, the ELF that amd64-bootstrap writes
(define-library (bootstrap sx-compiler export sx image)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-bootstrap image) sx-ab-image)
		(prefix (only (bootstrap sx-compiler export sx select) F) bootstrap/sx-compiler/export/sx/select:)
		(prefix (only (bootstrap sx-compiler export yair) F) bootstrap/sx-compiler/export/yair:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/sx/image"))
		(import-unit F bootstrap/sx-compiler/export/sx/select:F)
		# the constructors of Out, which sx-cc-yair has too
		(import-unit F bootstrap/sx-compiler/export/yair:F)
		(generate F (sx-export sx-ab-image "" '()))))
