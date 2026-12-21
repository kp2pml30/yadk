(import (core file) (core main) (core word-norm)
	(prefix (only (logic nat peano transport ring) F) ring:))

(define F (proof-file "layout.mm0"))
(import-unit F ring:F)

(theorem F pub wn_layout
	((G wff) (H O P B class) (nh #"G -> pNat H") (no #"G -> pNat O") (nb #"G -> pNat B") (ez #"G -> P = mz"))
	#"G -> pAdd (pAdd H (pAdd O P)) B = pAdd H (pAdd O B)"
	(let ((h (wn-atom 'H 'nh)) (o (wn-atom 'O 'no)) (p (wn-zero 'P 'ez)) (b (wn-atom 'B 'nb)))
		(wn-eq (wn-add (wn-add h (wn-add o p)) b) (wn-add h (wn-add o b))
			(lambda (n) 'pZeroNat))))

(theorem F pub wn_zero_nat ((G wff) (P class) (ez #"G -> P = mz"))
	#"G -> pNat P"
	(wn-nat (wn-zero 'P 'ez) (lambda (n) 'pZeroNat)))

(define main (proof-main F))
