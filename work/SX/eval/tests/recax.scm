# Stand-in until track C: nat-inc as a term with an axiomatic nat_inc_eq and nat_incEq
(define-library (SX eval tests recax)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX eval lemmas) F) SX/eval/lemmas:))
	(export F)
	(begin
		(define F (unit "SX/eval/tests/recax"))
		(import-unit F SX/eval/lemmas:F)
		(term F nat_inc ((X class)) class)
		# (match n ('Z '(B1 Z)) (('B0 m) `(B1 ,m)) (('B1 m) `(B0 ,(nat-inc m))))
		(def F nat_inc_step ((X class)) class
			#"ws_if (sx_head X = sym_Z) (sx_B1 sx_Z) (ws_if (sx_head X = sym_B0) (sx_B1 (sx_arg1 X)) (sx_B0 (nat_inc (sx_arg1 X))))")
		(axiom F nat_inc_eq ((X class)) #"sx_isNat X -> nat_inc X = nat_inc_step X")
		(axiom F nat_incEq ((X Y class)) #"X = Y -> nat_inc X = nat_inc Y")
		# the same with the recursive call through a graph, folded back by nat_inc2_app
		(term F nat_inc2 ((X class)) class)
		(term F nat_inc2_g () class)
		(term F app ((G X class)) class)
		(def F nat_inc2_step ((G X class)) class
			#"ws_if (sx_head X = sym_Z) (sx_B1 sx_Z) (ws_if (sx_head X = sym_B0) (sx_B1 (sx_arg1 X)) (sx_B0 (app G (sx_arg1 X))))")
		(axiom F nat_inc2_eq ((X class)) #"sx_isNat X -> nat_inc2 X = nat_inc2_step nat_inc2_g X")
		(axiom F nat_inc2_app ((X class)) #"app nat_inc2_g X = nat_inc2 X")
		(axiom F nat_inc2Eq ((X Y class)) #"X = Y -> nat_inc2 X = nat_inc2 Y")
		# an equation typed by an Option of Nat, its element premise X e. sxt_Nat
		(term F opt_inc ((X class)) class)
		(axiom F opt_inc_eq ((X class)) #"sx_isOption sxt_Nat X -> opt_inc X = ws_if (sx_head X = sym_None) sx_None (sx_Some (nat_inc (sx_arg1 X)))")
		# an equation typed by a List of Option of Nat
		(term F lo_hd ((X class)) class)
		(axiom F lo_hd_eq ((X class)) #"sx_isList (sxt_Option sxt_Nat) X -> lo_hd X = ws_if (sx_head X = sym_Nil) sx_None (sx_arg1 X)")
		# a call on the value of a call
		(def F nat_incc ((X class)) class #"ws_if (sx_head X = sym_Z) sx_Z (sx_B0 (nat_inc (nat_inc (sx_arg1 X))))")))
