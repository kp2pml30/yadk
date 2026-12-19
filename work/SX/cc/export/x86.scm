# The export of sx-cc-x86 but its recursive functions; its names carry their own `c-`
(define-library (SX cc export x86)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc export slice) sx-cc-slice)
		(only (SX cc x86) sx-cc-x86)
		(prefix (only (SX cc export base) F) SX/cc/export/base:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/x86"))
		(import-unit F SX/cc/export/base:F)
		(generate F (apply sx-export (sx-cc-slice sx-cc-x86)))))
