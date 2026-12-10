# Transpiled from R1.2.1/bytes/seq.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.2.1 bytes seq)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.1.1 byte) F) R1.1.1/byte:))
	(export F)
	(begin
		(define F (unit "R1.2.1/bytes/seq.mm1"))
		(import-unit F R1.1.1/byte:F)
		(def F bytes_at ((B class) (i b set)) wff #"iterEdge i b B")
		(def F bytes_seq ((B N class) (dummy b c i t set)) wff
			#"pNat N /\ (A. t (t ec. B -> E. i E. b zOp i b t)) /\ (A. i (word_below N i -> E. b bytes_at B i b)) /\ (A. i A. b (bytes_at B i b -> word_below N i /\ word_below word_mod8 b)) /\ A. i A. b A. c (bytes_at B i b -> bytes_at B i c -> b =s c)")
		(def F bytes_cat ((A N B class) (dummy b i j set)) class
			#"relationClass i b (bytes_at A i b \/ E. j (bytes_at B j b /\ pAdd N j = i))")
		(def F bytes_slice ((A S K class) (dummy b i j set)) class
			#"relationClass i b (word_below K i /\ E. j (pAdd S i = j /\ bytes_at A j b))")
		(def F bytes_empty () class #"mz")
		(def F bytes_one ((L class) (dummy b i set)) class #"relationClass i b (i = mz /\ b = L)")))
