(define-library (frontend lisp source text)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source primitives) flat)
		(prefix (only (frontend lisp source read) F) frontend/lisp/source/read:))
	(export F params-rule expr-rule gets-rule forms-rule)
	(begin
		(define (rule body) (str "relationClass i y (" body ")"))
		(define F (unit "frontend/lisp/source/text"))
		(import-unit F frontend/lisp/source/read:F)
		(def F lt_lambda () class #"lp_sym (lp_c3 lt_l sxt_a lt_m (lp_c3 lt_b lt_d sxt_a lm_nil))")
		(def F lt_letrec () class #"lp_sym (lp_c3 lt_l sxt_e sxt_t (lp_c3 lt_r sxt_e lt_c lm_nil))")
		(def F lt_if () class #"lp_sym (lp_c2 sxt_i sxt_f lm_nil)")
		(def F lt_defineWord ((L class)) class #"lp_c3 lt_d sxt_e sxt_f (lp_c3 sxt_i sxt_n sxt_e L)")
		(def F lt_define () class #"lp_sym (lt_defineWord lm_nil)")
		(def F lt_recordType () class
			#"lp_sym (lt_defineWord (lp_c sxt_minus (lp_c3 lt_r sxt_e lt_c (lp_c3 sxt_o lt_r lt_d (lp_c sxt_minus (lp_c2 sxt_t lt_y (lp_c2 lt_p sxt_e lm_nil)))))))")
		(def F lt_keyword ((X class)) wff
			#"((X = lt_lambda \/ X = lt_letrec) \/ (X = lt_if \/ X = lr_quote)) \/ (X = lt_define \/ X = lt_recordType)")
		(def F lt_isSymbol ((X class) (dummy l set)) wff #"E. l X = lp_sym l")
		(def F lt_isPair ((X class) (dummy a b set)) wff #"E. a E. b X = lm_pair a b")
		(def F lt_isLam ((E class) (dummy q b set)) wff #"E. q E. b E = lm_lam q b")
		(def F lt_free ((X class)) wff #"lt_isSymbol X /\ ~ lt_keyword X")
		(def F lt_main () class #"lp_sym (lp_c2 lt_m sxt_a (lp_c2 sxt_i sxt_n lm_nil))")
		(def F lt_has ((L V G class)) class #"yb_set G (lp_sym L) V")
		(def F lt_globals () class
			(flat #"lt_has (lp_c3 lt_v sxt_a lt_l (lp_c3 sxt_u sxt_e sxt_s lm_nil)) lm_values (
				lt_has (lp_c3 lt_c sxt_a lt_l (lp_c2 lt_l lr_slash (lp_c2 lt_c lt_c lm_nil))) lm_callcc (
				lt_has (lp_c3 lt_c sxt_a lt_l (lp_c3 lt_l sxt_minus lt_w (lp_c3 sxt_i sxt_t lt_h (lp_c3 sxt_minus lt_c sxt_u (lp_c3 lt_r lt_r sxt_e
					(lp_c3 sxt_n sxt_t sxt_minus (lp_c3 lt_c sxt_o sxt_n (lp_c3 sxt_t sxt_i sxt_n (lp_c3 sxt_u sxt_a sxt_t (lp_c3 sxt_i sxt_o sxt_n
						lm_nil)))))))))) lm_callcc (
				lt_has (lp_c3 lt_c sxt_a lt_l (lp_c2 lt_l sxt_minus (lp_c3 lt_w sxt_i sxt_t (lp_c2 lt_h sxt_minus
					(lp_c3 lt_v sxt_a lt_l (lp_c3 sxt_u sxt_e sxt_s lm_nil)))))) lm_cwv (
				lt_has (lp_c3 sxt_a lt_p lt_p (lp_c2 lt_l lt_y lm_nil)) lm_apply (
				lt_has (lp_c3 lt_c sxt_o sxt_n (lp_c sxt_s lm_nil)) (lm_prim lp_cons) (
				lt_has (lp_c3 lt_c sxt_a lt_r lm_nil) (lm_prim lp_car) (
				lt_has (lp_c3 lt_c lt_d lt_r lm_nil) (lm_prim lp_cdr) (
				lt_has (lp_c3 sxt_n sxt_u lt_l (lp_c2 lt_l sxt_question lm_nil)) (lm_prim lp_isNull) (
				lt_has (lp_c3 lt_p sxt_a sxt_i (lp_c2 lt_r sxt_question lm_nil)) (lm_prim lp_isPair) (
				lt_has (lp_c3 sxt_e sxt_q sxt_question lm_nil) (lm_prim lp_eq) (
				lt_has (lp_c3 sxt_e sxt_q lt_v (lp_c sxt_question lm_nil)) (lm_prim lp_eqv) (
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
				lt_has (lp_c3 sxt_e lt_r lt_r (lp_c2 sxt_o lt_r lm_nil)) (lm_prim lp_error) (
				lt_has (lp_c3 sxt_e sxt_x sxt_i (lp_c sxt_t lm_nil)) (lm_prim lp_exit) (
				lt_has (lp_c3 lt_w lt_r sxt_i (lp_c3 sxt_t sxt_e sxt_minus (lp_c3 sxt_s sxt_t lt_d (lp_c3 sxt_o sxt_u sxt_t lm_nil)))) (lm_prim lp_write) (
				lt_has (lp_c3 lt_r sxt_e sxt_a (lp_c2 lt_d sxt_minus (lp_c3 sxt_s sxt_t lt_d (lp_c2 sxt_i sxt_n lm_nil)))) (lm_prim lp_read)
				mz))))))))))))))))))))))))))"))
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
		(def F lt_isE ((S D E class)) class #"pr mz (pr S (pr D E))")
		(def F lt_isA ((S D E class)) class #"pr u1 (pr S (pr D E))")
		(def F lt_isR ((S D E class)) class #"pr u2 (pr S (pr D E))")
		(define expr-rule
			(flat #"E. s E. x (lt_free x /\ (x ec. s /\ y = lt_isE s x (lm_var x) \/
					~ x ec. s /\ E. v (pr x v e. lt_globals /\ y = lt_isE s x (lm_const v)))) \/
				E. s E. x (~ (lt_isSymbol x \/ lt_isPair x) /\ y = lt_isE s x (lm_const x)) \/
				E. s E. d y = lt_isE s (lp_two lr_quote d) (lm_const d) \/
				E. s E. d E. q E. t E. b E. e ((lt_params d q t /\ lt_isE (lt_both s t) b e e. i) /\ y = lt_isE s (lt_l3 lt_lambda d b) (lm_lam q e)) \/
				E. s E. d E. r E. b E. e ((lt_isR (lt_both s (lt_names r)) d r e. i /\ lt_isE (lt_both s (lt_names r)) b e e. i) /\
					y = lt_isE s (lt_l3 lt_letrec d b) (lm_rec r e)) \/
				E. s E. a E. b E. c E. e E. f E. g ((lt_isE s a e e. i /\ (lt_isE s b f e. i /\ lt_isE s c g e. i)) /\
					y = lt_isE s (lt_l4 lt_if a b c) (lm_if e f g)) \/
				E. s E. a E. d E. e ((~ lt_keyword a /\ lt_isA s (lm_pair a d) e e. i) /\ y = lt_isE s (lm_pair a d) (lm_call e)) \/
				E. s y = lt_isA s lm_nil lm_end \/
				E. s E. a E. d E. e E. f ((lt_isE s a e e. i /\ lt_isA s d f e. i) /\ y = lt_isA s (lm_pair a d) (lm_arg e f)) \/
				E. s y = lt_isR s lm_nil mz \/
				E. s E. x E. a E. d E. q E. b E. r (((lt_free x /\ ~ x ec. lt_names r) /\ (lt_isE s a (lm_lam q b) e. i /\ lt_isR s d r e. i)) /\
					y = lt_isR s (lm_pair (lp_two x a) d) (yb_set r x (pr q b)))"))
		(def F lt_exprRule ((dummy i y s x v a b c d e f g q r t set)) class (rule expr-rule))
		(def F lt_expr ((S D E class)) wff #"sx_ind lt_exprRule (lt_isE S D E)")
		(def F lt_let ((N A B class)) class #"lm_call (lm_arg (lm_lam (lm_qArg N lm_qEnd) B) (lm_arg A lm_end))")
		(def F lt_exit () class
			#"lm_call (lm_arg (lm_const (lm_prim lp_exit)) (lm_arg (lm_var mz) (lm_arg (lm_call (lm_arg (lm_var lt_main) (lm_arg (lm_var mz) lm_end))) lm_end)))")
		(define gets-rule
			(flat #"E. s E. f y = pr (pr s lm_nil) (pr s (pr f f)) \/
				E. x E. g E. d E. s E. z E. f E. e ((pr (pr (lt_add s g) d) (pr z (pr f e)) e. i /\ (x ec. U /\ lt_free g)) /\
					y = pr (pr s (lm_pair (lp_two x g) d)) (pr z (pr f (lt_let g (lm_const (lm_prim (lp_getter T x))) e))))"))
		(def F lt_getsRule ((T U class) (dummy i y x g d s z f e set)) class (rule gets-rule))
		(def F lt_gets ((T U S D Z F E class)) wff #"sx_ind (lt_getsRule T U) (pr (pr S D) (pr Z (pr F E)))")
		(define forms-rule
			(flat #"E. s (lt_main e. s /\ y = pr s (pr lm_nil lt_exit)) \/
				E. s E. x E. a E. d E. q E. b E. f ((lt_free x /\ (lt_expr (lt_add s x) a (lm_lam q b) /\ pr (lt_add s x) (pr d f) e. i)) /\
					y = pr s (pr (lm_pair (lt_l3 lt_define x a) d) (lt_let x (lm_rec (yb_set mz x (pr q b)) (lm_var x)) f))) \/
				E. s E. x E. a E. d E. e E. f (((lt_free x /\ (lt_expr s a e /\ ~ lt_isLam e)) /\ pr (lt_add s x) (pr d f) e. i) /\
					y = pr s (pr (lm_pair (lt_l3 lt_define x a) d) (lt_let x e f))) \/
				E. s E. a E. d E. e E. f ((lt_expr s a e /\ pr s (pr d f) e. i) /\ y = pr s (pr (lm_pair a d) (lt_let u1 e f))) \/
				E. s E. n E. m E. a E. q E. u E. p E. g E. d E. t E. z E. f E. e (
					((t = lm_pair (lm_pair lt_recordType (lm_pair n (lm_pair (lm_pair m a) (lm_pair p g)))) d /\ (lt_free n /\ (lt_free m /\ lt_free p))) /\
						((lm_isList a /\ lt_params a q u) /\ (lt_gets t u (lt_add (lt_add s m) p) g z f e /\ pr z (pr d f) e. i))) /\
					y = pr s (pr t (lt_let m (lm_const (lm_prim (lp_maker t q))) (lt_let p (lm_const (lm_prim (lp_tester t))) e))))"))
		(def F lt_formsRule ((dummy i y s x a b d e f q t u m p g n z set)) class (rule forms-rule))
		(def F lt_forms ((D E class)) wff #"sx_ind lt_formsRule (pr mz (pr D E))")
		(def F lm_text ((I E class) (dummy d set)) wff #"E. d (lr_reads I d /\ lt_forms d E)")))
