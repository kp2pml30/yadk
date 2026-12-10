# Transpiled from R2.4.1/host/host.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.4.1 host host)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 bytes seq) F) R1.2.1/bytes/seq:))
	(export F)
	(begin
		(define F (unit "R2.4.1/host/host.mm1"))
		(import-unit F R1.2.1/bytes/seq:F)
		(def F sys_ones4 ((A class)) class #"Tb1 (Tb1 (Tb1 (Tb1 A)))")
		(def F sys_ones16 ((A class)) class #"sys_ones4 (sys_ones4 (sys_ones4 (sys_ones4 A)))")
		(def F sys_zeros4 ((A class)) class #"Tb0 (Tb0 (Tb0 (Tb0 A)))")
		(def F sys_linuxMax () class
			#"sys_zeros4 (sys_zeros4 (sys_zeros4 (sys_ones16 (Tb1 (Tb1 (Tb1 mz))))))")
		(def F sys_eintr () class
			#"Tb0 (Tb0 (Tb1 (Tb1 (sys_ones4 (sys_ones4 (sys_ones4 (sys_ones16 (sys_ones16 (sys_ones16 mz)))))))))")
		(def F sys_fits ((N class)) wff #"pNat N /\ paLT N (ms sys_linuxMax)")
		(def F sys_count ((N R class)) wff #"pNat R /\ paLT R word_mod64 /\ (R = N \/ paLT R N)")
		(def F sys_errno ((R class)) wff
			#"pNat R /\ paLT R word_mod64 /\ (pAdd R u4 = word_mod64 \/ pAdd R (Tb1 u2) = word_mod64 \/ pAdd R (Tb1 (Tb1 u2)) = word_mod64 \/ pAdd R (Tb0 (Tb0 (Tb1 (Tb1 u1)))) = word_mod64 \/ pAdd R u20 = word_mod64)")
		(def F sys_response ((B N R D class)) wff
			#"(bytes_seq B N /\ sys_fits N) /\ ((sys_count N R /\ D = bytes_slice B mz R) \/ (sys_errno R /\ D = bytes_empty))")))
