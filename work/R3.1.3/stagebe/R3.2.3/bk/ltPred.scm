# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/ltPred.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk ltPred)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk defs) F) R3.1.3/stagebe/R3.2.3/bk/defs:)
		(prefix (only (R3.2.3 bk ltWord) F) R3.2.3/bk/ltWord:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/ltPred"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/defs:F)
		(import-unit F R3.2.3/bk/ltWord:F)
		(def F bk_ltDiff ((X Y D class)) wff #"x_word D /\ a64_wrap (pAdd Y D) = a64_wrap X")
		(def F bk_ltCandidate ((X Y B class)) wff
			#"(paLT X bk_half64 <-> paLT Y bk_half64) -> bk_ltResult X Y B")
		(def F bk_ltSelect ((X Y A C D class)) wff
			#"(C = mz -> bk_ltResult X Y D) /\ (~ C = mz -> bk_ltResult X Y A)")
		# Register meaning at each slot start. C, A, D are RCX, RAX and RDX; no condition on RFLAGS.
		(def F bk_ltState ((X Y Q C A D class)) wff
			#"Q = mz \/ (Q = u1 /\ C = X) \/ (Q = u2 /\ (C = X /\ A = Y)) \/ (Q = Tb1 u1 /\ (bk_ltDiff X Y C /\ A = Y)) \/ (Q = u4 /\ (bk_ltCandidate X Y C /\ A = Y)) \/ (Q = Tb1 u2 /\ (bk_ltCandidate X Y D /\ A = Y)) \/ (Q = Tb0 (Tb1 u1) /\ (bk_ltCandidate X Y D /\ C = Y)) \/ (Q = Tb1 (Tb1 u1) /\ (bk_ltCandidate X Y D /\ bk_topBit bk_half64 Y C)) \/ (Q = u8 /\ (bk_ltCandidate X Y D /\ bk_topBit bk_half64 Y A)) \/ (Q = Tb1 u4 /\ ((bk_ltCandidate X Y D /\ bk_topBit bk_half64 Y A) /\ C = X)) \/ (Q = Tb0 (Tb1 u2) /\ ((bk_ltCandidate X Y D /\ bk_topBit bk_half64 Y A) /\ bk_topBit bk_half64 X C)) \/ (Q = Tb1 (Tb1 u2) /\ bk_ltSelect X Y A C D) \/ (Q = Tb0 (Tb0 (Tb1 u1)) /\ bk_ltResult X Y A) \/ (Q = Tb1 (Tb0 (Tb1 u1)) /\ bk_ltResult X Y D)")))
