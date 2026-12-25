# A compiler that is correct for the eager meaning of the Lisp is so for the free one, as the eager runs of a text are allowed
(define-library (frontend lisp compiler free)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp source free-eager) F) frontend/lisp/source/free-eager:)
		(prefix (only (frontend lisp compiler linux) F) frontend/lisp/compiler/linux:)
		(prefix (only (frontend lisp compiler wasm) F) frontend/lisp/compiler/wasm:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/free"))
		(import-unit F frontend/lisp/source/free-eager:F)
		(import-unit F frontend/lisp/compiler/linux:F)
		(import-unit F frontend/lisp/compiler/wasm:F)

		(define (allowed on) `(iand anl (Lsyl ,on (iand (iand (La1i refines_id) anr) (iand (Lsyl lf_eagerIsAllowed anl) (La1i lfeFreeMayStop))))))
		(define (each-file step) `(!! alimi i (!! alimi o (imim2i (!! eximi p ,step)))))
		(theorem F lfcLinux ((i o p set))
			#"lm_text i p /\ refines (elf_regTraces o) (lm_linux (lm_limited lp_table lp_operations p)) -> lm_text i p /\ refines (elf_regTraces o) (lm_linux (lf_limited lp_table lp_operations p))"
			(allowed 'lccOnLinux))
		(theorem F lfcWasi ((i o p set))
			#"lm_text i p /\ refines (wasm_traces o) (lm_wasip1 (lm_limited lp_table lp_operations p)) -> lm_text i p /\ refines (wasm_traces o) (lm_wasip1 (lf_limited lp_table lp_operations p))"
			(allowed 'lccOnWasi))
		(theorem F pub lf_correctOf ((K class)) #"lm_correct K -> lf_correct K" (each-file 'lfcLinux))
		(theorem F pub lf_wasmCorrectOf ((K class)) #"lm_wasmCorrect K -> lf_wasmCorrect K" (each-file 'lfcWasi))))
