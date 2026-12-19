# The sizedness facts the evaluator proves `sx_sized` guards of track E's structural recursion with
(define-library (SX eval sized)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX rec size) F) SX/rec/size:))
	(export F)
	(begin
		(define F (unit "SX/eval/sized"))
		(import-unit F SX/rec/size:F)
		# symbols are numerals
		(theorem F pub sxe_tb0Nat ((A class) (h #"pNat A")) #"pNat (Tb0 A)" '(ax_mp h (ax_mp h pAddNat)))
		(theorem F pub sxe_tb1Nat ((A class) (h #"pNat A")) #"pNat (Tb1 A)" '(ax_mp (sxe_tb0Nat h) pSuccNat))
		(theorem F pub sxe_sized ((S L class) (h #"ws_isSet S") (k #"ws_isSet L") (l #"sx_lsized L")) #"sx_sized (sx_node S L)"
			'(ax_mp (ax_mp l (ax_mp k (ax_mp h sx_sizedNode))) anl))
		(theorem F pub sxe_lsized ((A T class) (h #"ws_isSet A") (k #"ws_isSet T") (l #"sx_sized A") (m #"sx_lsized T"))
			#"sx_lsized (ws_pr A T)"
			'(ax_mp (ax_mp m (ax_mp l (ax_mp k (ax_mp h sx_lsizedCons)))) anl))))
