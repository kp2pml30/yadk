# Stand-in until track C: nat-inc as a term with an axiomatic nat_inc_eq and nat_incEq; typing by sethood
(define-library (SX eval tests recax)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX eval lemmas) F) SX/eval/lemmas:))
	(export F)
	(begin
		(define F (unit "SX/eval/tests/recax"))
		(import-unit F SX/eval/lemmas:F)
		(def F sx_isNat ((X class)) wff #"ws_isSet X")
		(theorem F pub sx_isNat_Z () #"sx_isNat sx_Z" 'sx_Z_set)
		(theorem F pub sx_isNat_B0 ((X class) (h #"sx_isNat X") (k #"~ X = sx_Z")) #"sx_isNat (sx_B0 X)" '(sx_B0_set h))
		(theorem F pub sx_isNat_B1 ((X class) (h #"sx_isNat X")) #"sx_isNat (sx_B1 X)" '(sx_B1_set h))
		(term F nat_inc ((X class)) class)
		# (match n ('Z '(B1 Z)) (('B0 m) `(B1 ,m)) (('B1 m) `(B0 ,(nat-inc m))))
		(def F nat_inc_step ((X class)) class
			#"ws_if (sx_head X = sym_Z) (sx_B1 sx_Z) (ws_if (sx_head X = sym_B0) (sx_B1 (sx_arg1 X)) (sx_B0 (nat_inc (sx_arg1 X))))")
		(axiom F nat_inc_eq ((X class)) #"sx_isNat X -> nat_inc X = nat_inc_step X")
		(axiom F nat_incEq ((X Y class)) #"X = Y -> nat_inc X = nat_inc Y")))
