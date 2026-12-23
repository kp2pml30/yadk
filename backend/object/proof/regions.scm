# The arithmetic of the regions of objects. `lia` does not open a definition in a goal, so a theorem NAME comes from
# NAME_, whose conclusion is open
(define-library (backend object proof regions)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/regions"))
		(import-unit F logic/word/lia:F)
		(def F obl_region ((V R B U N class)) wff
			#"((pNat V /\ pNat R) /\ (pNat B /\ (pNat U /\ pNat N))) /\ (pAdd (pAdd U (pMul u8 R)) u8 = V /\ pAdd U N = pAdd V B)")
		(def F obl_slotAt ((V I Q class)) wff #"(pNat I /\ pNat Q) /\ pAdd Q (pAdd (pMul u8 I) u10) = V")
		(def F obl_within ((A K U N class)) wff #"(pNat A /\ pNat K) /\ (~ paLT A U /\ ~ paLT (pAdd U N) (pAdd A K))")
		(def F obl_clear ((A K B L class)) wff #"~ paLT B (pAdd A K) \/ ~ paLT A (pAdd B L)")
		(theorem F pub obl_clearSym ((A K B L class)) #"obl_clear A K B L -> obl_clear B L A K" '(bi1i orcomb))
		(theorem F obl_clearIn1 ((A K U N B L T M class))
			#"(pNat U /\ pNat N) /\ (pNat T /\ pNat M) -> obl_within A K U N -> obl_within B L T M -> ~ paLT T (pAdd U N) -> ~ paLT B (pAdd A K)"
			(proof (by lia :cert ((1 1) (2 1) (4 1)))))
		(theorem F obl_clearIn2 ((A K U N B L T M class))
			#"(pNat U /\ pNat N) /\ (pNat T /\ pNat M) -> obl_within A K U N -> obl_within B L T M -> ~ paLT U (pAdd T M) -> ~ paLT A (pAdd B L)"
			(proof (by lia :cert ((0 1) (3 1) (4 1)))))
		(theorem F pub obl_clearIn ((A K U N B L T M class))
			#"(pNat U /\ pNat N) /\ (pNat T /\ pNat M) -> obl_within A K U N -> obl_within B L T M -> obl_clear U N T M -> obl_clear A K B L"
			'(exp @ exp @ eord (exp @ orld @ imp @ imp @ imp obl_clearIn1) (exp @ orrd @ imp @ imp @ imp obl_clearIn2)))
		(theorem F obl_slotIn_ ((V R B U N I Q class))
			#"obl_region V R B U N -> obl_slotAt V I Q -> paLT I R -> (pNat Q /\ pNat u8) /\ (~ paLT Q U /\ ~ paLT (pAdd U N) (pAdd Q u8))"
			(proof (by lia :cert ((#false #false) (((0 1) (2 -1) (3 8)) ((1 -1) (2 1)))))))
		(theorem F pub obl_slotIn ((V R B U N I Q class))
			#"obl_region V R B U N -> obl_slotAt V I Q -> paLT I R -> obl_within Q u8 U N" 'obl_slotIn_)
		(theorem F obl_octetsIn_ ((V R B U N P K class))
			#"obl_region V R B U N -> pNat P /\ pNat K -> ~ paLT B (pAdd P K) -> (pNat (pAdd V P) /\ pNat K) /\ (~ paLT (pAdd V P) U /\ ~ paLT (pAdd U N) (pAdd (pAdd V P) K))"
			(proof (by lia :cert ((#false #false) (((0 1)) ((1 -1) (2 1)))))))
		(theorem F pub obl_octetsIn ((V R B U N P K class))
			#"obl_region V R B U N -> pNat P /\ pNat K -> ~ paLT B (pAdd P K) -> obl_within (pAdd V P) K U N" 'obl_octetsIn_)
		(theorem F obl_slotsLt ((V I J Q T class)) #"obl_slotAt V I Q -> obl_slotAt V J T -> paLT I J -> ~ paLT Q (pAdd T u8)"
			(proof (by lia :cert ((0 -1) (1 1) (2 8)))))
		(theorem F obl_leNe ((I J class)) #"pNat I /\ pNat J -> word_le J I -> (J = I \/ paLT J I)" (proof (by lia :cert ((0 1)))))
		(theorem F pub obl_slotsClear ((V I J Q T class)) #"obl_slotAt V I Q -> obl_slotAt V J T -> ~ I = J -> obl_clear Q u8 T u8"
			(let* ((i-nat '(Lsyl anl (Lsyl anl anll))) (j-nat '(Lsyl anl (Lsyl anl anlr))))
				`(exp @ exp @ Lmpd (sylc word_compare ,i-nat ,j-nat) @ eord
					(exp @ Lmpd (sylc obl_leNe (Lsyl (iand ,i-nat ,j-nat) anl) anr) @ eord
						(exp @ sylc absurd (Lsyl anr anll) (opsSym anr))
						(exp @ orld @ Lmpd anr (Lsyl (imp obl_slotsLt) (Lsyl (iand anlr anll) anll))))
					(exp @ orrd @ Lmpd anr (Lsyl (imp obl_slotsLt) (Lsyl anl anl))))))
		(theorem F obl_slotOctets_ ((V I Q P K class)) #"obl_slotAt V I Q -> pNat P /\ pNat K -> ~ paLT (pAdd V P) (pAdd Q u8)"
			(proof (by lia :cert ((0 1)))))
		(theorem F pub obl_slotOctets ((V I Q P K class)) #"obl_slotAt V I Q -> pNat P /\ pNat K -> obl_clear Q u8 (pAdd V P) K"
			'(exp (orld (imp obl_slotOctets_))))
		(theorem F obl_clearNe1 ((V R B U N V2 R2 B2 U2 N2 class))
			#"obl_region V R B U N -> obl_region V2 R2 B2 U2 N2 -> ~ paLT U2 (pAdd U N) -> ~ V = V2"
			(proof (by lia :cert (lt ((1 -1) (2 1) (4 1))))))
		(theorem F obl_clearNe2 ((V R B U N V2 R2 B2 U2 N2 class))
			#"obl_region V R B U N -> obl_region V2 R2 B2 U2 N2 -> ~ paLT U (pAdd U2 N2) -> ~ V = V2"
			(proof (by lia :cert (gt ((0 1) (3 -1) (4 1))))))
		(theorem F pub obl_clearNe ((V R B U N V2 R2 B2 U2 N2 class))
			#"obl_region V R B U N -> obl_region V2 R2 B2 U2 N2 -> obl_clear U N U2 N2 -> ~ V = V2"
			'(exp @ eord (imp obl_clearNe1) (imp obl_clearNe2)))))
