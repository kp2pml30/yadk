(define-library (frontend lisp source text)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:)
		(prefix (only (frontend sx text grammar) F) frontend/sx/text/grammar:))
	(export F flat params-rule expr-rule forms-rule)
	(begin
		# a formula written on more lines, without its tabs, which are no white space in MM0
		(define (flat s) (list->string (remove (λ (c) (eq? c #\tab)) (string->list s))))
		(define (rule body) (str "relationClass i y (" body ")"))
		(define F (unit "frontend/lisp/source/text"))
		(import-unit F frontend/lisp/source/primitives:F)
		(import-unit F frontend/sx/text/grammar:F)
		(def F lt_b () class #"Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))")
		(def F lt_c () class #"Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))")
		(def F lt_d () class #"Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))")
		(def F lt_g () class #"Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))")
		(def F lt_l () class #"Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))")
		(def F lt_m () class #"Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))")
		(def F lt_p () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))")
		(def F lt_r () class #"Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))")
		(def F lt_v () class #"Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))")
		(def F lt_w () class #"Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))")
		(def F lt_y () class #"Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1)))))")
		(def F lt_1 ((A S class)) class #"seq_cons A S")
		(def F lt_2 ((A B S class)) class #"seq_cons A (seq_cons B S)")
		(def F lt_3 ((A B C S class)) class #"seq_cons A (lt_2 B C S)")
		(def F lt_is ((S X class)) wff #"sxt_atom S X bytes_empty")
		(def F lt_name ((X N class) (dummy x set)) wff #"E. x (sx_isNat x /\ (X = sx_dName x /\ N = natv x))")
		(def F lt_lambda () class #"lt_3 lt_l sxt_a lt_m (lt_3 lt_b lt_d sxt_a mz)")
		(def F lt_rec () class #"lt_3 lt_r sxt_e lt_c mz")
		(def F lt_if () class #"lt_2 sxt_i sxt_f mz")
		(def F lt_define () class #"lt_3 lt_d sxt_e sxt_f (lt_3 sxt_i sxt_n sxt_e mz)")
		(def F lt_main () class #"lt_3 lt_m sxt_a sxt_i (lt_1 sxt_n mz)")
		(def F lt_keyword ((X class)) wff
			#"((lt_is lt_lambda X \/ lt_is lt_rec X) \/ (lt_is lt_if X \/ lt_is lt_define X)) \/ lt_is sxt_quote X")
		(def F lt_free ((X N class)) wff #"lt_name X N /\ ~ lt_keyword X")
		(def F lt_global ((X V class)) wff
			(flat #"lt_is (lt_3 sxt_t lt_r sxt_u (lt_1 sxt_e mz)) X /\ V = lp_true \/
				lt_is (lt_3 sxt_f sxt_a lt_l (lt_2 sxt_s sxt_e mz)) X /\ V = lm_false \/
				lt_is (lt_3 lt_v sxt_a lt_l (lt_3 sxt_u sxt_e sxt_s mz)) X /\ V = lm_values \/
				lt_is (lt_3 lt_c sxt_a lt_l (lt_3 lt_l lt_c lt_c mz)) X /\ V = lm_callcc \/
				lt_is (lt_3 lt_c lt_w lt_v mz) X /\ V = lm_cwv \/
				lt_is (lt_3 sxt_a lt_p lt_p (lt_2 lt_l lt_y mz)) X /\ V = lm_apply \/
				lt_is (lt_3 lt_c sxt_o sxt_n (lt_1 sxt_s mz)) X /\ V = lm_prim lp_cons \/
				lt_is (lt_3 lt_c sxt_a lt_r mz) X /\ V = lm_prim lp_car \/
				lt_is (lt_3 lt_c lt_d lt_r mz) X /\ V = lm_prim lp_cdr \/
				lt_is (lt_3 sxt_n sxt_u lt_l (lt_2 lt_l sxt_question mz)) X /\ V = lm_prim lp_isNull \/
				lt_is (lt_3 lt_p sxt_a sxt_i (lt_2 lt_r sxt_question mz)) X /\ V = lm_prim lp_isPair \/
				lt_is (lt_3 sxt_e sxt_q sxt_question mz) X /\ V = lm_prim lp_eq \/
				lt_is (lt_3 sxt_e sxt_q lt_v (lt_1 sxt_question mz)) X /\ V = lm_prim lp_eqv \/
				lt_is (lt_3 sxt_a lt_d lt_d mz) X /\ V = lm_prim lp_add \/
				lt_is (lt_3 sxt_s sxt_u lt_b mz) X /\ V = lm_prim lp_sub \/
				lt_is (lt_3 lt_m sxt_u lt_l mz) X /\ V = lm_prim lp_mul \/
				lt_is (lt_3 sxt_q sxt_u sxt_o (lt_3 sxt_t sxt_i sxt_e (lt_2 sxt_n sxt_t mz))) X /\ V = lm_prim lp_quotient \/
				lt_is (lt_3 lt_r sxt_e lt_m (lt_3 sxt_a sxt_i sxt_n (lt_3 lt_d sxt_e lt_r mz))) X /\ V = lm_prim lp_remainder \/
				lt_is (lt_3 sxt_e sxt_q sxt_u (lt_2 sxt_a lt_l mz)) X /\ V = lm_prim lp_equal \/
				lt_is (lt_3 lt_l sxt_e sxt_s (lt_1 sxt_s mz)) X /\ V = lm_prim lp_less \/
				lt_is (lt_3 sxt_i sxt_n sxt_t (lt_3 sxt_e lt_g sxt_e (lt_2 lt_r sxt_question mz))) X /\ V = lm_prim lp_isInteger \/
				lt_is (lt_3 sxt_s lt_y lt_m (lt_3 lt_b sxt_o lt_l (lt_1 sxt_question mz))) X /\ V = lm_prim lp_isSymbol \/
				lt_is (lt_3 lt_b sxt_o sxt_o (lt_3 lt_l sxt_e sxt_a (lt_2 sxt_n sxt_question mz))) X /\ V = lm_prim lp_isBoolean \/
				lt_is (lt_3 lt_p lt_r sxt_o (lt_3 lt_c sxt_e lt_d (lt_3 sxt_u lt_r sxt_e (lt_1 sxt_question mz)))) X /\ V = lm_prim lp_isProcedure \/
				lt_is (lt_3 sxt_e lt_r lt_r (lt_2 sxt_o lt_r mz)) X /\ V = lm_prim lp_error \/
				lt_is (lt_3 sxt_e sxt_x sxt_i (lt_1 sxt_t mz)) X /\ V = lm_prim lp_exit \/
				lt_is (lt_3 lt_w lt_r sxt_i (lt_2 sxt_t sxt_e mz)) X /\ V = lm_prim lp_write \/
				lt_is (lt_3 lt_r sxt_e sxt_a (lt_1 lt_d mz)) X /\ V = lm_prim lp_read"))
		(def F lt_l1 ((A class)) class #"sx_dPair A sx_dNil")
		(def F lt_l2 ((A B class)) class #"sx_dPair A (lt_l1 B)")
		(def F lt_l3 ((A B C class)) class #"sx_dPair A (lt_l2 B C)")
		(def F lt_l4 ((A B C D class)) class #"sx_dPair A (lt_l3 B C D)")
		(def F lt_valueRule ((dummy i y x n a b v w set)) class
			(flat #"relationClass i y (y = pr sx_dNil lm_nil \/
				E. x E. n (lt_name x n /\ y = pr x (lp_sym n)) \/
				E. x (sx_isNat x /\ y = pr (sx_dNumber x) (lp_nat (natv x))) \/
				E. a E. b E. v E. w ((pr a v e. i /\ pr b w e. i) /\ y = pr (sx_dPair a b) (lm_pair v w)))"))
		(def F lt_value ((D V class)) wff #"sx_ind lt_valueRule (pr D V)")
		(def F lt_add ((T N class) (dummy x set)) class #"{x | x ec. T \/ x = N}")
		(def F lt_both ((S T class) (dummy x set)) class #"{x | x ec. S \/ x ec. T}")
		(def F lt_names ((R class) (dummy x v set)) class #"{x | E. v pr x v e. R}")
		(define params-rule
			(flat #"y = pr sx_dNil (pr E U) \/
				E. x E. n E. d E. q E. t ((pr d (pr q t) e. i /\ (lt_free x n /\ ~ n ec. t)) /\ y = pr (sx_dPair x d) (pr (lm_qArg n q) (lt_add t n)))"))
		(def F lt_paramsRule ((E U class) (dummy i y x n d q t set)) class (rule params-rule))
		(def F lt_params ((D E U Q T class)) wff #"sx_ind (lt_paramsRule E U) (pr D (pr Q T))")
		(def F lt_isE ((S D E class)) class #"pr mz (pr S (pr D E))")
		(def F lt_isA ((S D E class)) class #"pr u1 (pr S (pr D E))")
		(def F lt_isR ((S D E class)) class #"pr u2 (pr S (pr D E))")
		(define expr-rule
			(flat #"
				E. s E. x E. n (lt_free x n /\ (n ec. s /\ y = lt_isE s x (lm_var n) \/
					~ n ec. s /\ E. v (lt_global x v /\ y = lt_isE s x (lm_const v)))) \/
				E. s E. x (sx_isNat x /\ y = lt_isE s (sx_dNumber x) (lm_const (lp_nat (natv x)))) \/
				E. s E. k E. d E. v ((lt_is sxt_quote k /\ lt_value d v) /\ y = lt_isE s (lt_l2 k d) (lm_const v)) \/
				E. s E. k E. d E. q E. t E. b E. e (((lt_is lt_lambda k /\ lt_params d lm_qEnd mz q t) /\ lt_isE (lt_both s t) b e e. i) /\
					y = lt_isE s (lt_l3 k d b) (lm_lam q e)) \/
				E. s E. k E. d E. x E. n E. q E. t E. b E. e (((lt_is lt_lambda k /\ lt_free x n) /\
					(lt_params d (lm_qRest n) (lt_add mz n) q t /\ lt_isE (lt_both s t) b e e. i)) /\ y = lt_isE s (lt_l4 k d x b) (lm_lam q e)) \/
				E. s E. k E. d E. r E. b E. e ((lt_is lt_rec k /\
					(lt_isR (lt_both s (lt_names r)) d r e. i /\ lt_isE (lt_both s (lt_names r)) b e e. i)) /\ y = lt_isE s (lt_l3 k d b) (lm_rec r e)) \/
				E. s E. k E. a E. b E. c E. e E. f E. g ((lt_is lt_if k /\ (lt_isE s a e e. i /\ (lt_isE s b f e. i /\ lt_isE s c g e. i))) /\
					y = lt_isE s (lt_l4 k a b c) (lm_if e f g)) \/
				E. s E. a E. d E. e ((~ lt_keyword a /\ lt_isA s (sx_dPair a d) e e. i) /\ y = lt_isE s (sx_dPair a d) (lm_call e)) \/
				E. s y = lt_isA s sx_dNil lm_end \/
				E. s E. a E. d E. e E. f ((lt_isE s a e e. i /\ lt_isA s d f e. i) /\ y = lt_isA s (sx_dPair a d) (lm_arg e f)) \/
				E. s y = lt_isR s sx_dNil mz \/
				E. s E. x E. n E. a E. d E. q E. b E. r (((lt_free x n /\ ~ n ec. lt_names r) /\
					(lt_isE s a (lm_lam q b) e. i /\ lt_isR s d r e. i)) /\ y = lt_isR s (sx_dPair (lt_l2 x a) d) (yb_set r n (pr q b)))"))
		(def F lt_exprRule ((dummy i y s x n v k a b c d e f g q r t set)) class (rule expr-rule))
		(def F lt_expr ((S D E class)) wff #"sx_ind lt_exprRule (lt_isE S D E)")
		(def F lt_let ((N A B class)) class #"lm_call (lm_arg (lm_lam (lm_qArg N lm_qEnd) B) (lm_arg A lm_end))")
		(def F lt_exit ((N class)) class
			#"lm_call (lm_arg (lm_const (lm_prim lp_exit)) (lm_arg (lm_var mz) (lm_arg (lm_call (lm_arg (lm_var N) (lm_arg (lm_var mz) lm_end))) lm_end)))")
		(define forms-rule
			(flat #"
				E. s E. m E. n ((lt_is lt_main m /\ lt_name m n) /\ (n ec. s /\ y = pr s (pr sx_dNil (lt_exit n)))) \/
				E. s E. k E. x E. n E. a E. d E. q E. b E. f (((lt_is lt_define k /\ lt_free x n) /\
					(lt_expr (lt_add s n) a (lm_lam q b) /\ pr (lt_add s n) (pr d f) e. i)) /\
					y = pr s (pr (sx_dPair (lt_l3 k x a) d) (lt_let n (lm_rec (yb_set mz n (pr q b)) (lm_var n)) f))) \/
				E. s E. k E. x E. n E. a E. d E. e E. f (((lt_is lt_define k /\ lt_free x n) /\
					((lt_expr s a e /\ ~ E. q E. b e = lm_lam q b) /\ pr (lt_add s n) (pr d f) e. i)) /\
					y = pr s (pr (sx_dPair (lt_l3 k x a) d) (lt_let n e f))) \/
				E. s E. a E. d E. e E. f ((lt_expr s a e /\ pr s (pr d f) e. i) /\ y = pr s (pr (sx_dPair a d) (lt_let u1 e f)))"))
		(def F lt_formsRule ((dummy i y s x m n k a b d e f q set)) class (rule forms-rule))
		(def F lt_forms ((D E class)) wff #"sx_ind lt_formsRule (pr mz (pr D E))")
		(def F lm_text ((I E class) (dummy d set)) wff #"E. d (sxt_text I d /\ lt_forms d E)")))
