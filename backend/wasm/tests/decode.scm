# The files are modules by elab/tests/wasm-binary/decode.scm, the binary format of model/wasm/wasm32 as a program
# Usage: decode.scm FILE ...
(import (owl toplevel) (ya sys) (only (wasm-binary decode) wasm-module))

(define (main sys)
	(for-each
		(λ (f) (if (not (wasm-module (bytevector->list (read-file (sys-fs sys) f)))) (error "decode: no module:" f)))
		(cdr (command-line sys)))
	0)
