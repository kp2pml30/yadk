(define-library (model yair bottom linux_amd64)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair bottom mem_raw) F) model/yair/bottom/mem_raw:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/linux_amd64"))
		(import-unit F model/yair/bottom/mem_raw:F)
		(def F linux_amd64_error ((R class) (dummy e set)) wff
			#"pNat R /\ E. e (word_below u1000 e /\ paLT mz e /\ pAdd R e = word_mod64)")
		(def F linux_amd64_count ((N R class)) wff #"pNat R /\ ~ paLT N R")
		(def F linux_amd64_readEvent ((F N R D class)) class #"pr mz (pr F (pr N (pr R D)))")
		(def F linux_amd64_writeEvent ((F B R class)) class #"pr u1 (pr F (pr B R))")
		(def F linux_amd64_exitEvent ((C class)) class #"pr (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))) C")
		(def F linux_amd64_readRel ((M F A N R M2 E class) (dummy w d set)) wff
			#"mem_raw_writable M A N /\ E. w E. d ((bytes_seq w N /\ M2 = seq_write M A w N) /\ (E = linux_amd64_readEvent F N R d /\ (linux_amd64_count N R /\ d = bytes_slice w mz R \/ linux_amd64_error R /\ d = bytes_empty)))")
		(def F linux_amd64_writeRel ((M F A N R E class)) wff
			#"mem_raw_readable M A N /\ (E = linux_amd64_writeEvent F (bytes_slice M A N) R /\ (linux_amd64_count N R \/ linux_amd64_error R))")
		(def F linux_amd64_mmapRel ((M N R M2 class) (dummy i b set)) wff
			#"linux_amd64_error R /\ M2 = M \/ (pNat R /\ ~ paLT u800000000000 (pAdd R N)) /\ (A. i A. b (bytes_at M i b -> ~ seq_win R N i) /\ M2 = seq_write M R (seq_rep mz N) N)")
		(def F linux_amd64_read ((F A N class)) class #"pr u4 (pr mz (pr F (pr A N)))")
		(def F linux_amd64_write ((F A N class)) class #"pr u4 (pr u1 (pr F (pr A N)))")
		(def F linux_amd64_mmap ((N class)) class #"pr u4 (pr u2 N)")
		(def F linux_amd64_exit ((C class)) class #"pr u4 (pr (Tb1 u1) C)")
		(def F linux_amd64_op ((O G M V M2 E class) (dummy f a n x p c r set)) wff
			#"E. n E. c E. r ((yb_at G n (yb_bv u40) c /\ V = pr (yb_bv u40) r) /\ (E. f E. a E. x E. p ((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ (O = linux_amd64_read f a n /\ linux_amd64_readRel M x p c r M2 E \/ O = linux_amd64_write f a n /\ (linux_amd64_writeRel M x p c r E /\ M2 = M))) \/ O = linux_amd64_mmap n /\ (linux_amd64_mmapRel M c r M2 /\ E = mz)))")))
