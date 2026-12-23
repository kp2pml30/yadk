# The export of the types of a source program: sx-source
(define-library (frontend sx text export source)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend sx source syntax) sx-source)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/export/source"))
		(import-unit F bootstrap/sx-compiler/export/base:F)
		(generate F (sx-export sx-source "" '()))))
