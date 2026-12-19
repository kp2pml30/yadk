# The export of sx-cc-base but its recursive functions; List and Option are the encoding's
(define-library (SX cc export base)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc export slice) sx-cc-slice)
		(only (SX cc base) sx-cc-base)
		(prefix (only (SX cc export nat) F) SX/cc/export/nat:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/base"))
		(import-unit F SX/cc/export/nat:F)
		(generate F (apply sx-export (sx-cc-slice sx-cc-base)))))
