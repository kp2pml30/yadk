(define-library (model yair bottom wasip1)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm wasm32 wasi_io) F) model/wasm/wasm32/wasi_io:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/wasip1"))
		(import-unit F model/wasm/wasm32/wasi_io:F)
		(def F wasip1_error ((R class) (dummy e set)) wff #"pNat R /\ E. e (wp1_errno e /\ pAdd R e = word_mod64)")
		(def F wasip1_reply ((N S R class)) wff #"linux_amd64_count N S /\ R = S \/ wasip1_error R")
		(def F wasip1_readRel ((M F A N R M2 E class) (dummy w s set)) wff
			#"((yb_bits u20 F /\ yb_bits u20 N) /\ mem_raw_writable M A N) /\ (wasip1_error R /\ (M2 = M /\ E = mz) \/ E. w E. s ((bytes_seq w N /\ M2 = seq_write M A w N) /\ (wp1_event mz F w N s E /\ wasip1_reply N s R)))")
		(def F wasip1_writeRel ((M F A N R E class) (dummy s set)) wff
			#"((yb_bits u20 F /\ yb_bits u20 N) /\ mem_raw_readable M A N) /\ (wasip1_error R /\ E = mz \/ E. s (wp1_event u1 F (bytes_slice M A N) N s E /\ wasip1_reply N s R))")
		(def F wasip1_growRel ((M P R M2 class)) wff
			#"yb_bits u20 P /\ (linux_amd64_mmapRel M (pMul P u10000) R M2 /\ (linux_amd64_error R \/ ~ paLT u100000000 (pAdd R (pMul P u10000))))")
		(def F wasip1_exitRel ((C E class)) wff #"paLT C (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) /\ E = linux_amd64_exitEvent C")
		(def F wasip1_read ((F A N class)) class #"pr u10 (pr mz (pr F (pr A N)))")
		(def F wasip1_write ((F A N class)) class #"pr u10 (pr u1 (pr F (pr A N)))")
		(def F wasip1_grow ((P class)) class #"pr u10 (pr u2 P)")
		(def F wasip1_exit ((C class)) class #"pr u10 (pr (Tb1 u1) C)")
		(def F wasip1_op ((O G M V M2 E class) (dummy f a n x p c r set)) wff
			#"E. n E. c E. r ((yb_at G n (yb_bv u40) c /\ V = pr (yb_bv u40) r) /\ (E. f E. a E. x E. p ((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ (O = wasip1_read f a n /\ wasip1_readRel M x p c r M2 E \/ O = wasip1_write f a n /\ (wasip1_writeRel M x p c r E /\ M2 = M))) \/ O = wasip1_grow n /\ (wasip1_growRel M c r M2 /\ E = mz)))")))
