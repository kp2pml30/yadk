(define-library (model yair bottom mem_raw)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair bottom value) F) model/yair/bottom/value:)
		(prefix (only (logic seq core) F) logic/seq/core:))
	(export F)
	(begin
		(define F (unit "model/yair/bottom/mem_raw"))
		(import-unit F model/yair/bottom/value:F)
		(import-unit F logic/seq/core:F)
		(def F mem_raw_readable ((M A N class)) wff #"bytes_seq (bytes_slice M A N) N")
		(def F mem_raw_writable ((M A N class)) wff #"mem_raw_readable M A N")
		(def F mem_raw_le ((K X class) (dummy i b x set)) class
			#"relationClass i b (word_below K i /\ E. x (x = X /\ word_octet x i b))")
		(def F mem_raw_size ((K class)) wff #"K = u1 \/ K = u8")
		(def F mem_raw_loadRel ((M A K X class)) wff
			#"(mem_raw_size K /\ mem_raw_readable M A K) /\ (yb_bits (pMul u8 K) X /\ bytes_slice M A K = mem_raw_le K X)")
		(def F mem_raw_storeRel ((M A K X M2 class)) wff
			#"(mem_raw_size K /\ mem_raw_writable M A K) /\ (yb_bits (pMul u8 K) X /\ M2 = seq_write M A (mem_raw_le K X) K)")
		(def F mem_raw_forgetRel ((M A N M2 class) (dummy w set)) wff
			#"mem_raw_writable M A N /\ E. w (bytes_seq w N /\ M2 = seq_write M A w N)")
		(def F mem_raw_load ((A K class)) class #"pr u2 (pr mz (pr A K))")
		(def F mem_raw_store ((A K B class)) class #"pr u2 (pr u1 (pr A (pr K B)))")
		(def F mem_raw_forget ((A N class)) class #"pr u2 (pr u2 (pr A N))")
		(def F mem_raw_op ((F G M V M2 class) (dummy a p k b x set)) wff
			#"E. a E. p E. k E. b E. x (yb_at G a (yb_bv u40) p /\ (F = mem_raw_load a k /\ (mem_raw_loadRel M p k x /\ (V = pr (yb_bv (pMul u8 k)) x /\ M2 = M)) \/ F = mem_raw_store a k b /\ (yb_at G b (yb_bv (pMul u8 k)) x /\ (mem_raw_storeRel M p k x M2 /\ V = mz)) \/ F = mem_raw_forget a b /\ (yb_at G b (yb_bv u40) x /\ (mem_raw_forgetRel M p x M2 /\ V = mz))))")))
