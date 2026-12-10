# Transpiled from R3.2.1/r321.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R3.2.1 r321)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R3.2.1 lower main) F) R3.2.1/lower/main:)
		(prefix (only (hello R3.2.1 lower size) F) R3.2.1/lower/size:)
		(prefix (only (hello R3.2.1 lower complete) F) R3.2.1/lower/complete:))
	(export F)
	(begin
		(define F (unit "R3.2.1/r321.mm1"))
		(import-unit F R3.2.1/lower/main:F)
		(import-unit F R3.2.1/lower/size:F)
		(import-unit F R3.2.1/lower/complete:F)))
