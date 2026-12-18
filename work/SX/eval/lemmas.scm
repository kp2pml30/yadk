# The inference rules the evaluator (SX eval eval) builds its proofs from
(define-library (SX eval lemmas)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX eval standin syms) F) SX/eval/standin/syms:))
	(export F)
	(begin
		(define F (unit "SX/eval/lemmas"))
		(import-unit F SX/eval/standin/syms:F)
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
			'(ax_mp (ax_mp k Teqeq2) (ax_mp (ax_mp h Teqeq1) bitr)))))
