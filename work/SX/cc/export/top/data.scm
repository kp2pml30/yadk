# The export of sx-top-data, prefix c_
(define-library (SX cc export top data)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc export slice) sx-cc-slice)
		(only (SX cc top data) sx-top-data)
		(only (SX cc yair) sx-cc-yair)
		(only (SX cc fe wasm) sx-fe-wasm)
		(only (SX cc fe tmpl) sx-fe-tmpl)
		(only (SX cc fe front) sx-fe-front)
		(prefix (only (SX cc export fe front) F) SX/cc/export/fe/front:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/top/data"))
		(import-unit F SX/cc/export/fe/front:F)
		(generate F
			(apply sx-export
				(sx-cc-slice sx-top-data "c_"
					(list (cons sx-cc-yair "c_") (cons sx-fe-wasm "c_") (cons sx-fe-tmpl "c_") (cons sx-fe-front "c_")))))))
