# The export of sx-cc-wr but its recursive functions
(define-library (SX cc export wr)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc export slice) sx-cc-slice)
		(only (SX cc wr) sx-cc-wr)
		(prefix (only (SX cc export x86) F) SX/cc/export/x86:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/wr"))
		(import-unit F SX/cc/export/x86:F)
		(generate F (apply sx-export (sx-cc-slice sx-cc-wr)))))
