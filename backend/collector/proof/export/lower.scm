# The export of the lowering with a collector: sx-collector-lower
(define-library (backend collector proof export lower)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend collector lower) sx-collector-lower)
		(prefix (only (backend object proof export lower) F) backend/object/proof/export/lower:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/export/lower"))
		(import-unit F backend/object/proof/export/lower:F)
		(generate F (sx-export sx-collector-lower "" '()))))
