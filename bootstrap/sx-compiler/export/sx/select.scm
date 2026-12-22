# The export of sx-ab-select, the instruction selection of amd64-bootstrap
(define-library (bootstrap sx-compiler export sx select)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend amd64-bootstrap select) sx-ab-select)
		(prefix (only (bootstrap sx-compiler export sx ins) F) bootstrap/sx-compiler/export/sx/ins:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/sx/select"))
		(import-unit F bootstrap/sx-compiler/export/sx/ins:F)
		(generate F (sx-export sx-ab-select "" '()))))
