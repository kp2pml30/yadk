# The export of the SX compiler for the bottom subset, a unit per SX program: sx-yair-bottom, the bottom subset's syntax
(define-library (bootstrap sx-compiler export sx bottom)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (model yair bottom syntax) sx-yair-bottom)
		(prefix (only (bootstrap sx-compiler rec pred) F) bootstrap/sx-compiler/rec/pred:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/sx/bottom"))
		(import-unit F bootstrap/sx-compiler/rec/pred:F)
		(generate F (sx-export sx-yair-bottom "" '()))))
