# The export of the WASM backend's image: sx-bw-image
(define-library (backend wasm proof export image)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (backend wasm image) sx-bw-image)
		(prefix (only (backend wasm proof export select) F) backend/wasm/proof/export/select:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/export/image"))
		(import-unit F backend/wasm/proof/export/select:F)
		(generate F (sx-export sx-bw-image "" '()))))
