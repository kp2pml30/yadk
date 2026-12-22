# The export of sx-ar-refboot, YAIR to the bottom subset with an arena
(define-library (bootstrap sx-compiler export sx arena)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap arena refboot) sx-ar-refboot)
		(prefix (only (bootstrap sx-compiler export sx refboot) F) bootstrap/sx-compiler/export/sx/refboot:)
		(prefix (only (bootstrap sx-compiler export sx bottom) F) bootstrap/sx-compiler/export/sx/bottom:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/sx/arena"))
		(import-unit F bootstrap/sx-compiler/export/sx/refboot:F)
		(import-unit F bootstrap/sx-compiler/export/sx/bottom:F)
		(generate F (sx-export sx-ar-refboot "" '()))))
