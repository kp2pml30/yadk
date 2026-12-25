(define-library (model yair bottom wasip1)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm wasm32 wasi_io) F) model/wasm/wasm32/wasi_io:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/wasip1"))
		(import-unit F model/wasm/wasm32/wasi_io:F)
		(def F wasip1_error ((R X class)) wff #"pNat R /\ (wp1_errno X /\ pAdd R X = word_mod64)")
		(def F wasip1_reply ((S L R E class) (dummy e set)) wff #"R = S /\ E = L \/ E. e (wasip1_error R e /\ E = w32_failedEvent L e)")
		(def F wasip1_readRel ((M F A N R M2 E class) (dummy w s l e set)) wff
			#"((yb_bits u20 F /\ yb_bits u20 N) /\ mem_raw_writable M A N) /\ (E. e (wasip1_error R e /\ (M2 = M /\ E = w32_refusedEvent mz F e)) \/ E. w E. s E. l ((bytes_seq w N /\ M2 = seq_write M A w N) /\ (wp1_event mz F w N s l /\ wasip1_reply s l R E)))")
		(def F wasip1_writeRel ((M F A N R E class) (dummy s l e set)) wff
			#"((yb_bits u20 F /\ yb_bits u20 N) /\ mem_raw_readable M A N) /\ (E. e (wasip1_error R e /\ E = w32_refusedEvent u1 F e) \/ E. s E. l (wp1_event u1 F (bytes_slice M A N) N s l /\ wasip1_reply s l R E))")
		(def F wasip1_read ((F A N class)) class #"pr u10 (pr mz (pr F (pr A N)))")
		(def F wasip1_write ((F A N class)) class #"pr u10 (pr u1 (pr F (pr A N)))")
		(def F wasip1_op ((O G M V M2 E class) (dummy f a n x p c r set)) wff
			#"E. f E. a E. n E. x E. p E. c E. r (((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ (yb_at G n (yb_bv u40) c /\ V = pr (yb_bv u40) r)) /\ (O = wasip1_read f a n /\ wasip1_readRel M x p c r M2 E \/ O = wasip1_write f a n /\ (wasip1_writeRel M x p c r E /\ M2 = M)))")))
