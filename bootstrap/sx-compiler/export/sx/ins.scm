# The export of sx-ab-ins, the instructions of the backend amd64-bootstrap
(define-library (bootstrap sx-compiler export sx ins)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-bootstrap ins) sx-ab-ins)
		(prefix (only (bootstrap sx-compiler export sx bottom) F) bootstrap/sx-compiler/export/sx/bottom:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/sx/ins"))
		(import-unit F bootstrap/sx-compiler/export/sx/bottom:F)
		(generate F (sx-export sx-ab-ins "" '()))))
