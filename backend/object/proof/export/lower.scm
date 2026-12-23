# The export of the lowering: sx-object-lower
(define-library (backend object proof export lower)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend object lower) sx-object-lower)
		(prefix (only (backend object proof export syntax) F) backend/object/proof/export/syntax:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/export/lower"))
		(import-unit F backend/object/proof/export/syntax:F)
		(generate F (sx-export sx-object-lower "" '()))))
