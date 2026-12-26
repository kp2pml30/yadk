# The export of the records of the baseline compiler: sx-bl-format
(define-library (backend baseline proof export format)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend baseline format) sx-bl-format)
		(prefix (only (backend amd64-baseline proof export select) F) backend/amd64-baseline/proof/export/select:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/export/format"))
		(import-unit F backend/amd64-baseline/proof/export/select:F)
		(generate F (sx-export sx-bl-format "" '()))))
