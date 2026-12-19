# The export of sx-cc-bk-image but its recursive functions, over yair's names with c_
(define-library (SX cc export bk image)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc export slice) sx-cc-slice)
		(only (SX cc yair) sx-cc-yair)
		(only (SX cc bk image) sx-cc-bk-image)
		(prefix (only (SX cc export bk layout) F) SX/cc/export/bk/layout:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/bk/image"))
		(import-unit F SX/cc/export/bk/layout:F)
		(generate F (apply sx-export (sx-cc-slice sx-cc-bk-image "" (list (cons sx-cc-yair "c_")))))))
