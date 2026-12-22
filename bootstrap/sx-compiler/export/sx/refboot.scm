# The export of sx-yair-refboot, the subset of YAIR that the frontend writes
(define-library (bootstrap sx-compiler export sx refboot)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (model yair refboot) sx-yair-refboot)
		(prefix (only (bootstrap sx-compiler rec pred) F) bootstrap/sx-compiler/rec/pred:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/sx/refboot"))
		(import-unit F bootstrap/sx-compiler/rec/pred:F)
		(generate F (sx-export sx-yair-refboot "" '()))))
