# The inference rules the evaluator (SX eval eval) builds its proofs from
(define-library (SX eval lemmas)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX enc types) F) SX/enc/types:)
		(prefix (only (SX rec size) F) SX/rec/size:))
	(export F)
	(begin
		(define F (unit "SX/eval/lemmas"))
		(import-unit F SX/enc/types:F)
		(import-unit F SX/rec/size:F)
		(theorem F pub sxe_sym ((A B class) (h #"A = B")) #"B = A"
			'(ax_mp h Teqcom))
		(theorem F pub sxe_neTr ((A B C class) (h #"A = B") (k #"~ B = C")) #"~ A = C"
			'(mt (bi1i (ax_mp h Teqeq1)) k))
		(theorem F pub sxe_eqJoin ((A B C class) (h #"A = C") (k #"B = C")) #"A = B"
			'(mEqTr h (ax_mp k Teqcom)))
		(theorem F pub sxe_neJoin ((A B C D class) (h #"A = C") (k #"B = D") (n #"~ C = D")) #"~ A = B"
			'(sxe_neTr h (sxn_necom (sxe_neTr k (sxn_necom n)))))
		(theorem F pub sxe_ifT ((p wff) (A B class) (h #"p")) #"ws_if p A B = A"
			'(ax_mp h ws_ifT))
		(theorem F pub sxe_ifF ((p wff) (A B class) (h #"~ p")) #"ws_if p A B = B"
			'(ax_mp h ws_ifF))
		(theorem F pub sxe_neCar ((X Y L M class) (h #"~ X = Y")) #"~ ws_pr X L = ws_pr Y M"
			'(mt (Lsyl anl ws_prInj) h))
		(theorem F pub sxe_neCdr ((X Y L M class) (h #"~ L = M")) #"~ ws_pr X L = ws_pr Y M"
			'(mt (Lsyl anr ws_prInj) h))
		(theorem F pub sxe_neNode ((S A B class) (h #"~ A = B")) #"~ sx_node S A = sx_node S B"
			'(sxe_neCdr h))
		(theorem F pub sxe_eqCong ((A B C D class) (h #"A = C") (k #"B = D")) #"A = B <-> C = D"
			'(ax_mp (ax_mp k Teqeq2) (ax_mp (ax_mp h Teqeq1) bitr)))
		(theorem F pub sxe_nanL ((a b wff) (h #"~ a")) #"~ (a /\ b)" '(mt anl h))
		(theorem F pub sxe_nanR ((a b wff) (h #"~ b")) #"~ (a /\ b)" '(mt anr h))
		(theorem F pub sxe_orL ((a b wff) (h #"a")) #"a \/ b" '(ax_mp h orl))
		(theorem F pub sxe_orR ((a b wff) (h #"b")) #"a \/ b" '(ax_mp h orr))
		(theorem F pub sxe_nor ((a b wff) (h #"~ a") (k #"~ b")) #"~ (a \/ b)" '(mpbir notor (iani h k)))
		(theorem F pub sxe_msNe ((A B class) (h #"pNat A") (k #"pNat B") (n #"~ A = B")) #"~ ms A = ms B"
			'(mt (ax_mp (ax_mp k (ax_mp h pPeano2)) bi1) n))
		# sx_sized of values, for the guards of structural recursion; symbols are numerals
		(theorem F pub sxe_tb0Nat ((A class) (h #"pNat A")) #"pNat (Tb0 A)" '(ax_mp h (ax_mp h pAddNat)))
		(theorem F pub sxe_tb1Nat ((A class) (h #"pNat A")) #"pNat (Tb1 A)" '(ax_mp (sxe_tb0Nat h) pSuccNat))
		(theorem F pub sxe_sized ((S L class) (h #"ws_isSet S") (k #"ws_isSet L") (l #"sx_lsized L")) #"sx_sized (sx_node S L)"
			'(ax_mp (ax_mp l (ax_mp k (ax_mp h sx_sizedNode))) anl))
		(theorem F pub sxe_lsized ((A T class) (h #"ws_isSet A") (k #"ws_isSet T") (l #"sx_sized A") (m #"sx_lsized T"))
			#"sx_lsized (ws_pr A T)"
			'(ax_mp (ax_mp m (ax_mp l (ax_mp k (ax_mp h sx_lsizedCons)))) anl))))
