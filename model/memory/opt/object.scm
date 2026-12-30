(define-library (model memory opt object)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory opt raw) F) model/memory/opt/raw:))
	(export F)
	(begin
		(define F (unit "model/memory/opt/object"))
		(import-unit F model/memory/opt/raw:F)))
