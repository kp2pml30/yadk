# The export of sx-fe-walk, prefix c_, but what reaches code-size and r34-iter (their decreases wait for track C)
(define-library (SX cc export fe walk)
	(import (owl toplevel)
		(core file)
		(only (SX export export) sx-export)
		(only (SX cc export slice) sx-cc-slice)
		(only (SX cc yair) sx-cc-yair)
		(only (SX cc fe wasm) sx-fe-wasm)
		(only (SX cc fe tmpl) sx-fe-tmpl)
		(only (SX cc fe front) sx-fe-front)
		(only (SX cc fe walk) sx-fe-walk)
		(prefix (only (SX cc export fe front) F) SX/cc/export/fe/front:))
	(export F)
	(begin
		(define F (unit "SX/cc/export/fe/walk"))
		(import-unit F SX/cc/export/fe/front:F)
		(generate F
			(apply sx-export
				(sx-cc-slice sx-fe-walk "c_"
					(list (cons sx-cc-yair "c_") (cons sx-fe-wasm "c_") (cons sx-fe-tmpl "c_") (cons sx-fe-front "c_"))
					'(code-size r34-iter))))))
