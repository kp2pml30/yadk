# The whole compiler's export: sx-cc-bk-image
(define-library (SX cc full bk image)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (SX cc bk image) sx-cc-bk-image)
		(only (SX cc yair) sx-cc-yair)
		(prefix (only (SX cc full bk layout) F) SX/cc/full/bk/layout:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/bk/image"))
		(import-unit F SX/cc/full/bk/layout:F)
		(generate F (sx-export sx-cc-bk-image "" (list (cons sx-cc-yair "c_"))))))
