# Transpiled once from R3.1.1/stage/R2.2-zf.1b/zf1b.mm1 at 2b1af38; this is the source
(define-library (model wasm all)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm run milestone) F) model/wasm/run/milestone:)
		(prefix (only (model wasm test tests) F) model/wasm/test/tests:)
		(prefix (only (model wasm test control) F) model/wasm/test/control:))
	(export F)
	(begin
		(define F (unit "model/wasm/all"))
		(import-unit F model/wasm/run/milestone:F)
		(import-unit F model/wasm/test/tests:F)
		(import-unit F model/wasm/test/control:F)))
