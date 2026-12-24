# When the dialect may end with the text in a value as its message
(define-library (frontend lisp lower proof tells)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/tells"))
		(import-unit F frontend/lisp/lower/proof/linked:F)
		(def F lz_tellsText ((W S V class) (dummy t n set)) wff
			(flat #"lz_mayStop W S /\ (A. t A. n (V = lp_utf8 t /\ bytes_seq t n -> pr S (pr (lm_err t) mz) e. W) /\
				(~ E. t E. n (V = lp_utf8 t /\ bytes_seq t n) -> lz_mayFail W S))"))
))
