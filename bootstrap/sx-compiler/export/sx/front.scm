# The export of sx-fs-refboot, Core to YAIR
(define-library (bootstrap sx-compiler export sx front)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (frontend sx refboot) sx-fs-refboot)
		(prefix (only (bootstrap sx-compiler export sx core) F) bootstrap/sx-compiler/export/sx/core:)
		(prefix (only (bootstrap sx-compiler export sx refboot) F) bootstrap/sx-compiler/export/sx/refboot:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/sx/front"))
		(import-unit F bootstrap/sx-compiler/export/sx/core:F)
		(import-unit F bootstrap/sx-compiler/export/sx/refboot:F)
		(generate F (sx-export sx-fs-refboot "" '()))))
