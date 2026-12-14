# Transpiled once from R3.1.3/backend/wr8.mm1 at 53d8059; this is the source
(define-library (R3.1.3 backend wr8)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 a64 model) F) R3.2.3/a64/model:))
	(export F)
	(begin
		(define F (unit "R3.1.3/backend/wr8"))
		(import-unit F R3.2.3/a64/model:F)
		# Native one-octet write in the loaded image, including the frame outside its byte interval
		(def F p4_wr8 ((M A V W class) (dummy i set)) wff
			#"((x_seq W /\ x_len W = x_len M) /\ a64_at W A mz V) /\ A. i (pNat i -> (paLT i (x_offset A) \/ ~ paLT i (pAdd (x_offset A) u1)) -> x_at W i = x_at M i)")))
