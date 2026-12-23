(define-library (model linux io)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model trace) F) model/trace:)
		(prefix (only (model amd64 sequence) F) model/amd64/sequence:)
		(prefix (only (model yair bottom linux_amd64) F) model/yair/bottom/linux_amd64:))
	(export F)
	(begin
		(define F (unit "model/linux/io"))
		(import-unit F model/trace:F)
		(import-unit F model/amd64/sequence:F)
		(import-unit F model/yair/bottom/linux_amd64:F)
		(def F io_ok ((O class)) class #"pr mz O")
		(def F io_err () class #"pr u1 mz")
		(def F io_cat ((A B class)) class #"bytes_cat A (x_len A) B")
		(def F io_low ((O class) (dummy i b x set)) class
			#"relationClass i b (finiteNat b /\ E. x (bytes_at O i x /\ paRem x word_mod8 b))")
		(def F io_starts ((S A class) (dummy i b set)) wff
			#"x_seq A /\ A. i A. b (bytes_at A i b -> bytes_at S i b)")
		(def F io_reading ((A class)) class #"pr mz A")
		(def F io_result ((R B class)) class #"pr u1 (pr R B)")
		(def F io_failed () class #"pr u2 mz")
		(def F io_moved ((N R class)) wff #"(paLT mz R /\ ~ paLT N R) /\ ~ linux_amd64_error R")
		(def F io_at ((bound i set) (F (class i)) (a f set)) wff #"A. i (i = a -> f = F)")
		(def F io_read ((bound i set) (F (class i)) (S E T class) (dummy a n r d f set)) wff
			#"E. a E. n E. r E. d ((S = io_reading a /\ (paLT mz n /\ E = linux_amd64_readEvent mz n r d)) /\ ((io_moved n r /\ bytes_seq d r) /\ T = io_reading (io_cat a d) \/ (r = mz /\ d = mz) /\ E. f (io_at i F a f /\ T = io_result f mz) \/ (linux_amd64_error r /\ d = mz) /\ T = io_failed))")
		(def F io_write ((S E T class) (dummy o w n b r set)) wff
			#"E. o E. w E. n E. b E. r (((S = io_result (io_ok o) w /\ (paLT mz n /\ (bytes_seq b n /\ io_starts (io_low o) (io_cat w b)))) /\ E = linux_amd64_writeEvent u1 b r) /\ (io_moved n r /\ T = io_result (io_ok o) (io_cat w (seq_take b r)) \/ (r = mz \/ linux_amd64_error r) /\ T = io_failed))")
		(def F io_exit ((S E class) (dummy o w set)) wff
			#"E. o E. w (S = io_result (io_ok o) w /\ w = io_low o) /\ E = linux_amd64_exitEvent mz \/ S = io_result io_err mz /\ E = linux_amd64_exitEvent u1 \/ ~ S = mz /\ (E = linux_amd64_exitEvent u2 \/ E = linux_amd64_exitEvent (Tb1 u1))")
		(def F io_step ((bound i set) (F (class i)) (dummy s t e u set)) class
			#"relationClass s t (E. e E. u (t = pr e u /\ (io_read i F s e u \/ io_write s e u \/ io_exit s e /\ u = mz)))")
		(def F io_traces ((bound i set) (F (class i)) (dummy s set)) class
			#"traces {s | s = io_reading mz} (io_step i F)")))
