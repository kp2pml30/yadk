# The export of the WASM backend's instruction selection: sx-bw-select
(define-library (backend wasm proof export select)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend wasm select) sx-bw-select)
		(prefix (only (backend wasm proof export module) F) backend/wasm/proof/export/module:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/export/select"))
		(import-unit F backend/wasm/proof/export/module:F)
		(generate F (sx-export sx-bw-select "" '()))))
