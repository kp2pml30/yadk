# The whole compiler's export: sx-top-compile, c_r34_compile
(define-library (SX cc full top compile)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (SX cc top compile) sx-top-compile)
		(only (SX cc yair) sx-cc-yair)
		(only (SX cc fe wasm) sx-fe-wasm)
		(only (SX cc fe tmpl) sx-fe-tmpl)
		(only (SX cc fe front) sx-fe-front)
		(only (SX cc fe walk) sx-fe-walk)
		(only (SX cc top data) sx-top-data)
		(prefix (only (SX cc full fe walk) F) SX/cc/full/fe/walk:)
		(prefix (only (SX cc full top data) F) SX/cc/full/top/data:)
		(prefix (only (SX cc full bk cv) F) SX/cc/full/bk/cv:))
	(export F)
	(begin
		(define F (unit "SX/cc/full/top/compile"))
		(import-unit F SX/cc/full/fe/walk:F)
		(import-unit F SX/cc/full/top/data:F)
		(import-unit F SX/cc/full/bk/cv:F)
		(generate F
			(sx-export sx-top-compile "c_"
				(list (cons sx-cc-yair "c_") (cons sx-fe-wasm "c_") (cons sx-fe-tmpl "c_") (cons sx-fe-front "c_") (cons sx-fe-walk "c_") (cons sx-top-data "c_"))))))
