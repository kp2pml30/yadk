# The export of sx-fs-core, the Core that the compiler reads
(define-library (bootstrap sx-compiler export sx core)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend sx core) sx-fs-core)
		(prefix (only (bootstrap sx-compiler rec pred) F) bootstrap/sx-compiler/rec/pred:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/sx/core"))
		(import-unit F bootstrap/sx-compiler/rec/pred:F)
		(generate F (sx-export sx-fs-core "" '()))))
