(define-library (example octet gate)
	(import (owl toplevel)
		(core file)
		(prefix (only (example octet top) F) example/octet/top:))
	(export F)
	(begin
		(define F (unit "example/octet/gate"))
		(import-unit F example/octet/top:F)))
