# Transpiled once from R3.1.3/backend/wr8.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout wr8)
	(import (owl toplevel)
		(core file)
		(prefix (only (model amd64 mem model) F) model/amd64/mem/model:))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/wr8"))
		(import-unit F model/amd64/mem/model:F)
		# Native one-octet write in the loaded image, including the frame outside its byte interval
		(def F p4_wr8 ((M A V W class) (dummy i set)) wff
			#"((x_seq W /\ x_len W = x_len M) /\ a64_at W A mz V) /\ A. i (pNat i -> (paLT i (x_offset A) \/ ~ paLT i (pAdd (x_offset A) u1)) -> x_at W i = x_at M i)")))
