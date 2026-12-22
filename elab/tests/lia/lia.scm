(import (core file) (core main)
	(prefix (only (logic word lia) F) lia:))

(define F (proof-file "lia.mm0"))
(import-unit F lia:F)

(theorem F pub la_t_lit () #"paLT u8 u10 /\ ~ u4 = u8 /\ pAdd u8 u8 = u10" (proof (by lia)))
(theorem F pub la_t_lt ((G wff) (H class) (nh #"G -> pNat H")) #"G -> paLT H (pAdd H u8)" (proof (by lia)))
(theorem F pub la_t_rip ((Q J class))
	#"pNat Q -> pNat J -> pAdd (pAdd Q (pMul (Tb0 (Tb1 u1)) J)) (pAdd (pAdd u1 u1) u4) = pAdd Q (pMul (Tb0 (Tb1 u1)) (ms J))"
	(proof (by lia)))
(theorem F pub la_t_win ((Y class))
	#"pNat Y -> paLT Y u1000 -> paLT (pAdd Y u8) (pAdd u1000 u8) /\ ~ paLT (pAdd u1000 u8) (pAdd Y u8)"
	(proof (by lia :cert (((0 1)) ((0 1))))))
(theorem F pub la_t_trans ((A B C class)) #"pNat A -> paLT A B -> paLT B C -> paLT A C" (proof (by lia :cert ((0 1) (1 1)))))
(theorem F pub la_t_leLt ((A B C class)) #"pNat A -> (A = B \/ paLT A B) -> paLT B C -> paLT A C" (proof (by lia :cert ((0 1) (1 1)))))
(theorem F pub la_t_nltLe ((A B class)) #"pNat A -> pNat B -> ~ paLT A B -> (B = A \/ paLT B A)" (proof (by lia :cert ((0 1)))))
(theorem F pub la_t_ne ((A class)) #"pNat A -> ~ A = pAdd A u1 /\ ~ pAdd u1 A = A" (proof (by lia)))
(theorem F pub la_t_stk ((F H G class))
	#"pNat F -> pAdd (pAdd u10000000 u8000) F = H -> pNat G -> pAdd (pAdd H u8) G = pAdd u10000000 u10000 -> (pNat H /\ (u10000000 = H \/ paLT u10000000 H)) /\ ((pAdd H u8 = pAdd u10000000 u10000 \/ paLT (pAdd H u8) (pAdd u10000000 u10000)) /\ paLT (pAdd H u8) word_mod64)"
	(proof (by lia :cert ((#false ((0 1))) (((1 1)) ((1 1)))))))
(theorem F pub la_t_cell ((Y F class))
	#"pNat Y -> paLT Y u1000 -> pNat F -> ~ paLT (pAdd (pAdd u10000000 u8000) F) (pAdd (pAdd u10000000 (pMul u8 Y)) u8)"
	(proof (by lia :cert ((0 8)))))
(theorem F pub la_t_gap ((L A C B class))
	#"pNat L -> pNat A -> pNat C -> pAdd (ms A) C = B -> pAdd (pAdd (pAdd L (pMul u8 A)) u8) (pMul u8 C) = pAdd L (pMul u8 B)"
	(proof (by lia :cert ((0 8)))))
(theorem F pub la_t_or ((i set)) #"finiteNat i -> paLT i u8 -> (i = u10 \/ ~ paLT u8 i)" (proof (by lia :cert (r ((0 1))))))
(theorem F pub la_t_rule ((C class)) #"paLT (pThe C) (pAdd (pThe C) u1)" (proof (by lia pTheNat)))
# a step of the proof is a fact
(theorem F pub la_t_step ((G wff) (A B class) (na #"G -> pNat A") (e #"G -> pAdd A u8 = B")) #"G -> paLT A B"
	(proof
		(s #"G -> pAdd (ms A) (Tb1 (Tb1 u1)) = B" (by lia :cert ((0 1))))
		(by lia :cert ((0 1)))))
# B is a natural only by the gap of A < B
(theorem F pub la_t_ltLe ((A B C class)) #"pNat A -> paLT A B -> (B = C \/ paLT B C) -> paLT A C" (proof (by lia :cert ((0 1) (1 1)))))
(def F la_t_box ((A B C class)) wff #"(pNat A /\ pAdd A u8 = B) /\ paLT B C")
(theorem F pub la_t_def ((A B C class)) #"la_t_box A B C -> paLT (pAdd A u4) C" (proof (by lia :cert ((0 1) (1 1)))))

(define main (proof-main F))
