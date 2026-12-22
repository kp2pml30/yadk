# What a certified run of the compiler is proved over: its export, and the equations of ./code and ./ops
(define-library (bootstrap sx-compiler fast run)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx-compiler export sx main) F) bootstrap/sx-compiler/export/sx/main:)
		(prefix (only (bootstrap sx-compiler fast ops) F) bootstrap/sx-compiler/fast/ops:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/fast/run"))
		(import-unit F bootstrap/sx-compiler/export/sx/main:F)
		(import-unit F bootstrap/sx-compiler/fast/ops:F)))
