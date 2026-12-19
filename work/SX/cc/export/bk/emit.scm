# The export of sx-cc-bk-emit but its recursive functions
(define-library (SX cc export bk emit)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc export slice) sx-cc-slice)
		(only (SX cc bk emit) sx-cc-bk-emit)
		(prefix (only (SX cc export wr) F) SX/cc/export/wr:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/bk/emit"))
		(import-unit F SX/cc/export/wr:F)
		(generate F (apply sx-export (sx-cc-slice sx-cc-bk-emit)))))
