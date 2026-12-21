# The whole compiler's export: sx-top-compile, c_r34_compile
(define-library (bootstrap sx-compiler export top compile)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx-compiler src top compile) sx-top-compile)
		(only (bootstrap sx-compiler src yair) sx-cc-yair)
		(only (bootstrap sx-compiler src fe wasm) sx-fe-wasm)
		(only (bootstrap sx-compiler src fe tmpl) sx-fe-tmpl)
		(only (bootstrap sx-compiler src fe front) sx-fe-front)
		(only (bootstrap sx-compiler src fe walk) sx-fe-walk)
		(only (bootstrap sx-compiler src top data) sx-top-data)
		(prefix (only (bootstrap sx-compiler export fe walk) F) bootstrap/sx-compiler/export/fe/walk:)
		(prefix (only (bootstrap sx-compiler export top data) F) bootstrap/sx-compiler/export/top/data:)
		(prefix (only (bootstrap sx-compiler export bk cv) F) bootstrap/sx-compiler/export/bk/cv:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/top/compile"))
		(import-unit F bootstrap/sx-compiler/export/fe/walk:F)
		(import-unit F bootstrap/sx-compiler/export/top/data:F)
		(import-unit F bootstrap/sx-compiler/export/bk/cv:F)
		(generate F
			(sx-export sx-top-compile "c_"
				(list (cons sx-cc-yair "c_") (cons sx-fe-wasm "c_") (cons sx-fe-tmpl "c_") (cons sx-fe-front "c_") (cons sx-fe-walk "c_") (cons sx-top-data "c_"))))))
