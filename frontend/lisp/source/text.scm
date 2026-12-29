(define-library (frontend lisp source text)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source read) F) frontend/lisp/source/read:))
	(export F params-rule expr-rule forms-rule)
	(begin
		(define (rule body) (str "relationClass i y (" body ")"))
		(define F (unit "frontend/lisp/source/text"))
		(import-unit F frontend/lisp/source/read:F)
		(def F lt_free ((X class) (dummy l k set)) wff #"E. l (X = lp_sym l /\ ~ E. k l = lp_c sxt_hash k)")
		(def F lt_define () class #"lp_sym (lp_c3 lt_d sxt_e sxt_f (lp_c3 sxt_i sxt_n sxt_e lm_nil))")
		(def F lt_main () class #"lp_sym (lp_c2 lt_m sxt_a (lp_c2 sxt_i sxt_n lm_nil))")
		(def F lt_has ((L V G class)) class #"yb_set G (lp_sym L) V")
		(def F lt_bytevector ((L class)) class #"lp_c3 lt_b lt_y sxt_t (lp_c3 sxt_e lt_v sxt_e (lp_c2 lt_c sxt_t (lp_c2 sxt_o lt_r L)))")
		(def F lt_globals () class
			(flat #"lt_has (lp_c3 lt_v sxt_a lt_l (lp_c3 sxt_u sxt_e sxt_s lm_nil)) lm_values (
				lt_has (lp_c3 lt_c sxt_a lt_l (lp_c2 lt_l sxt_minus (lp_c3 lt_w sxt_i sxt_t (lp_c2 lt_h sxt_minus
					(lp_c3 lt_v sxt_a lt_l (lp_c3 sxt_u sxt_e sxt_s lm_nil)))))) lm_cwv (
				lt_has (lp_c3 sxt_a lt_p lt_p (lp_c2 lt_l lt_y lm_nil)) lm_apply (
				lt_has (lp_c3 lt_c sxt_o sxt_n (lp_c sxt_s lm_nil)) (lm_prim lp_cons) (
				lt_has (lp_c3 lt_c sxt_a lt_r lm_nil) (lm_prim lp_car) (
				lt_has (lp_c3 lt_c lt_d lt_r lm_nil) (lm_prim lp_cdr) (
				lt_has (lp_c3 sxt_n sxt_u lt_l (lp_c2 lt_l sxt_question lm_nil)) (lm_prim lp_isNull) (
				lt_has (lp_c3 lt_p sxt_a sxt_i (lp_c2 lt_r sxt_question lm_nil)) (lm_prim lp_isPair) (
				lt_has (lp_c3 sxt_e sxt_q sxt_question lm_nil) (lm_prim lp_eq) (
				lt_has (lp_c3 sxt_e sxt_q lt_v (lp_c sxt_question lm_nil)) (lm_prim lp_eq) (
				lt_has (lp_c sxt_plus lm_nil) (lm_prim lp_add) (
				lt_has (lp_c sxt_minus lm_nil) (lm_prim lp_sub) (
				lt_has (lp_c sxt_star lm_nil) (lm_prim lp_mul) (
				lt_has (lp_c3 sxt_q sxt_u sxt_o (lp_c3 sxt_t sxt_i sxt_e (lp_c2 sxt_n sxt_t lm_nil))) (lm_prim lp_quotient) (
				lt_has (lp_c3 lt_r sxt_e lt_m (lp_c3 sxt_a sxt_i sxt_n (lp_c3 lt_d sxt_e lt_r lm_nil))) (lm_prim lp_remainder) (
				lt_has (lp_c lr_equals lm_nil) (lm_prim lp_equal) (
				lt_has (lp_c lr_less lm_nil) (lm_prim lp_less) (
				lt_has (lp_c3 sxt_i sxt_n sxt_t (lp_c3 sxt_e lt_g sxt_e (lp_c2 lt_r sxt_question lm_nil))) (lm_prim lp_isInteger) (
				lt_has (lp_c3 sxt_s lt_y lt_m (lp_c3 lt_b sxt_o lt_l (lp_c sxt_question lm_nil))) (lm_prim lp_isSymbol) (
				lt_has (lp_c3 lt_b sxt_o sxt_o (lp_c3 lt_l sxt_e sxt_a (lp_c2 sxt_n sxt_question lm_nil))) (lm_prim lp_isBoolean) (
				lt_has (lp_c3 lt_p lt_r sxt_o (lp_c3 lt_c sxt_e lt_d (lp_c3 sxt_u lt_r sxt_e (lp_c sxt_question lm_nil)))) (lm_prim lp_isProcedure) (
				lt_has (lt_bytevector (lp_c sxt_question lm_nil)) (lm_prim lp_isBytes) (
				lt_has (lp_c3 lt_l sxt_i sxt_s (lp_c3 sxt_t sxt_minus sxt_greater (lt_bytevector lm_nil))) (lm_prim lp_ofList) (
				lt_has (lt_bytevector (lp_c sxt_minus (lp_c3 lt_l sxt_e sxt_n (lp_c3 lt_g sxt_t lt_h lm_nil)))) (lm_prim lp_length) (
				lt_has (lt_bytevector (lp_c3 sxt_minus sxt_u lt_c8 (lp_c2 sxt_minus lt_r (lp_c2 sxt_e sxt_f lm_nil)))) (lm_prim lp_at) (
				lt_has (lp_c3 sxt_t lt_y lt_p (lp_c3 sxt_e lt_d sxt_question lm_nil)) (lm_prim lp_isTyped) (
				lt_has (lp_c3 sxt_t lt_y lt_p (lp_c2 sxt_e lt_d lm_nil)) (lm_prim lp_type) (
				lt_has (lp_c3 sxt_t lt_y lt_p (lp_c3 sxt_e sxt_minus sxt_n (lp_c3 sxt_a lt_m sxt_e lm_nil))) (lm_prim lp_typeName) (
				lt_has (lp_c3 sxt_i sxt_n sxt_n (lp_c2 sxt_e lt_r lm_nil)) (lm_prim lp_inner) (
				lt_has (lp_c3 sxt_e lt_r lt_r (lp_c2 sxt_o lt_r lm_nil)) (lm_prim lp_error) (
				lt_has (lp_c2 lr_less lr_less lm_nil) (lm_prim lp_shl) (
				lt_has (lp_c2 sxt_greater sxt_greater lm_nil) (lm_prim lp_shr) (
				lt_has (lp_c2 lt_b sxt_a (lp_c2 sxt_n lt_d lm_nil)) (lm_prim lp_band) (
				lt_has (lp_c2 lt_b sxt_i (lp_c2 sxt_o lt_r lm_nil)) (lm_prim lp_bior) (
				lt_has (lp_c2 lt_b sxt_x (lp_c2 sxt_o lt_r lm_nil)) (lm_prim lp_bxor) (
				lt_has (lp_c3 sxt_s lt_y lt_m (lp_c3 lt_b sxt_o lt_l (lp_c2 sxt_minus sxt_greater
					(lp_c3 sxt_o lt_c sxt_t (lp_c3 sxt_e sxt_t sxt_s lm_nil))))) (lm_prim lp_nameOf) (
				lt_has (lp_c3 sxt_o lt_c sxt_t (lp_c3 sxt_e sxt_t sxt_s (lp_c2 sxt_minus sxt_greater
					(lp_c3 sxt_s lt_y lt_m (lp_c3 lt_b sxt_o lt_l lm_nil))))) (lm_prim lp_symbolOf)
				mz))))))))))))))))))))))))))))))))))))"))
		(def F lt_l3 ((A B C class)) class #"lm_pair A (lp_two B C)")
		(def F lt_l4 ((A B C D class)) class #"lm_pair A (lt_l3 B C D)")
		(def F lt_add ((T N class) (dummy x set)) class #"{x | x ec. T \/ x = N}")
		(def F lt_both ((S T class) (dummy x set)) class #"{x | x ec. S \/ x ec. T}")
		(def F lt_names ((R class) (dummy x v set)) class #"{x | E. v pr x v e. R}")
		(define params-rule
			(flat #"y = pr lm_nil (pr lm_qEnd mz) \/
				E. x (lt_free x /\ y = pr x (pr (lm_qRest x) (lt_add mz x))) \/
				E. x E. d E. q E. t ((pr d (pr q t) e. i /\ (lt_free x /\ ~ x ec. t)) /\ y = pr (lm_pair x d) (pr (lm_qArg x q) (lt_add t x)))"))
		(def F lt_paramsRule ((dummy i y x d q t set)) class (rule params-rule))
		(def F lt_params ((D Q T class)) wff #"sx_ind lt_paramsRule (pr D (pr Q T))")
		(def F lt_let ((N A B class)) class #"lm_call (lm_arg (lm_lam (lm_qArg N lm_qEnd) B) (lm_arg A lm_end))")
		(def F lt_isE ((S D E class)) class #"pr mz (pr S (pr D E))")
		(def F lt_isA ((S D E class)) class #"pr u1 (pr S (pr D E))")
		(def F lt_isR ((S D E class)) class #"pr u2 (pr S (pr D E))")
		(define expr-rule
			(flat #"E. s E. x (lt_free x /\ (x ec. s /\ y = lt_isE s x (lm_var x) \/
					~ x ec. s /\ E. v (pr x v e. lt_globals /\ y = lt_isE s x (lm_const v)))) \/
				E. s E. d y = lt_isE s (lp_two lt_quote d) (lm_const d) \/
				E. s E. d E. q E. t E. b E. e ((lt_params d q t /\ lt_isE (lt_both s t) b e e. i) /\ y = lt_isE s (lt_l3 lt_lambda d b) (lm_lam q e)) \/
				E. s E. d E. r E. b E. e ((lt_isR (lt_both s (lt_names r)) d r e. i /\ lt_isE (lt_both s (lt_names r)) b e e. i) /\
					y = lt_isE s (lt_l3 lt_letrec d b) (lm_rec r e)) \/
				E. s E. a E. b E. c E. e E. f E. g ((lt_isE s a e e. i /\ (lt_isE s b f e. i /\ lt_isE s c g e. i)) /\
					y = lt_isE s (lt_l4 lt_if a b c) (lm_if e f g)) \/
				E. s E. a E. b E. e E. f ((lt_isE s a e e. i /\ lt_isE s b f e. i) /\ y = lt_isE s (lt_l3 lt_seq a b) (lm_seq e f)) \/
				E. s E. x E. a E. b E. e E. f (((lt_free x /\ lt_isE s a e e. i) /\ lt_isE (lt_add s x) b f e. i) /\
					y = lt_isE s (lt_l4 lt_letWord x a b) (lt_let x e f)) \/
				E. s E. a E. d E. e (lt_isA s (lm_pair a d) e e. i /\ y = lt_isE s (lm_pair a d) (lm_call e)) \/
				E. s y = lt_isA s lm_nil lm_end \/
				E. s E. a E. d E. e E. f ((lt_isE s a e e. i /\ lt_isA s d f e. i) /\ y = lt_isA s (lm_pair a d) (lm_arg e f)) \/
				E. s y = lt_isR s lm_nil mz \/
				E. s E. x E. a E. d E. q E. b E. r (((lt_free x /\ ~ x ec. lt_names r) /\ (lt_isE s a (lm_lam q b) e. i /\ lt_isR s d r e. i)) /\
					y = lt_isR s (lm_pair (lp_two x a) d) (yb_set r x (pr q b)))"))
		(def F lt_exprRule ((dummy i y s x v a b c d e f g q r t set)) class (rule expr-rule))
		(def F lt_expr ((S D E class)) wff #"sx_ind lt_exprRule (lt_isE S D E)")
		(def F lt_lambdas ((S D R class)) wff #"sx_ind lt_exprRule (lt_isR S D R)")
		(def F lt_defines ((T X A class)) wff #"T = lt_l3 lt_define X A")
		(def F lt_isLambda ((A class) (dummy b set)) wff #"E. b A = lm_pair lt_lambda b")
		(define group-rule
			(flat #"E. g (~ E. t E. x E. a E. d (g = lm_pair t d /\ (lt_defines t x a /\ lt_isLambda a)) /\ y = pr g (pr lm_nil g)) \/
				E. t E. x E. a E. d E. r E. g ((pr d (pr r g) e. i /\ (lt_defines t x a /\ lt_isLambda a)) /\
					y = pr (lm_pair t d) (pr (lm_pair (lp_two x a) r) g))"))
		(def F lt_groupRule ((dummy i y x a d g r t set)) class (rule group-rule))
		(def F lt_group ((D R G class)) wff #"sx_ind lt_groupRule (pr D (pr R G))")
		(def F lt_taken ((S class)) class #"lt_both S (lt_names lt_globals)")
		(define forms-rule
			(flat #"E. s (lt_main e. s /\ y = pr s (pr lm_nil (lm_var lt_main))) \/
				E. s E. t E. x E. a E. d E. e E. f (((lt_defines t x a /\ ~ lt_isLambda a) /\ ((lt_free x /\ ~ x ec. lt_taken s) /\ lt_expr s a e)) /\
					(pr (lt_add s x) (pr d f) e. i /\ y = pr s (pr (lm_pair t d) (lt_let x e f)))) \/
				E. s E. d E. p E. g E. r E. f (((lt_group d p g /\ ~ p = lm_nil) /\
					(lt_lambdas (lt_both s (lt_names r)) p r /\ ~ E. x (x ec. lt_taken s /\ x ec. lt_names r))) /\
					(pr (lt_both s (lt_names r)) (pr g f) e. i /\ y = pr s (pr d (lm_rec r f))))"))
		(def F lt_formsRule ((dummy i y s x a d e f g p r t set)) class (rule forms-rule))
		(def F lt_forms ((D E class)) wff #"sx_ind lt_formsRule (pr mz (pr D E))")
		(def F lm_text ((I E class) (dummy d set)) wff #"E. d (lr_reads I d /\ lt_forms d E)")))
