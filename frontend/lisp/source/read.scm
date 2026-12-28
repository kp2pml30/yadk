(define-library (frontend lisp source read)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/read"))
		(import-unit F frontend/lisp/source/primitives:F)
		(def F lr_bang () class #"Tb1 u10")
		(def F lr_double () class #"Tb0 (Tb1 u8)")
		(def F lr_dollar () class #"Tb0 (Tb0 (Tb1 u4))")
		(def F lr_and () class #"Tb0 (Tb1 (Tb1 u4))")
		(def F lr_point () class #"Tb0 (Tb1 (Tb1 (Tb1 u2)))")
		(def F lr_colon () class #"Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1))))")
		(def F lr_semicolon () class #"Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1))))")
		(def F lr_less () class #"Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))")
		(def F lr_equals () class #"Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u1))))")
		(def F lr_at () class #"u40")
		(def F lr_escapes () class #"Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 u1)))))")
		(def F lr_hat () class #"Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 u1)))))")
		(def F lr_bar () class #"Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))")
		(def F lr_tilde () class #"Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))")
		(def F lr_delete () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))")
		(def F lp_scalar ((C class)) wff
			(flat #"paLT C (pAdd u100000 u10000) /\ ~ sxt_from (pAdd (pAdd u8000 u4000) (pAdd u1000 u800)) C
				(Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))))))))))))"))
		(def F lp_more ((A B C class)) wff #"paLT B u40 /\ C = pAdd (pMul A u40) B")
		(def F lp_rune ((C L M class) (dummy a b c d e f set)) wff
			(flat #"paLT C u80 /\ L = lp_c C M \/
				E. a E. b (((paLT a u20 /\ lp_more a b C) /\ ~ paLT C u80) /\ L = lp_c2 (pAdd (pAdd u80 u40) a) (pAdd u80 b) M) \/
				E. a E. b E. c E. e (((paLT a u10 /\ (lp_more a b e /\ lp_more e c C)) /\ (~ paLT C u800 /\ lp_scalar C)) /\
					L = lp_c3 (pAdd (pAdd u80 (pAdd u40 u20)) a) (pAdd u80 b) (pAdd u80 c) M) \/
				E. a E. b E. c E. d E. e E. f (((paLT a u8 /\ (lp_more a b e /\ (lp_more e c f /\ lp_more f d C))) /\ (~ paLT C u10000 /\ lp_scalar C)) /\
					L = lp_c2 (pAdd (pAdd (pAdd u80 u40) (pAdd u20 u10)) a) (pAdd u80 b) (lp_c2 (pAdd u80 c) (pAdd u80 d) M))"))
		(def F lp_decodesRule ((dummy i y c o p l set)) class
			#"relationClass i y (y = pr lm_nil lm_nil \/ E. c E. o E. p E. l ((pr p l e. i /\ lp_rune c o p) /\ y = pr o (lp_c c l)))")
		(def F lp_decodes ((O L class)) wff #"sx_ind lp_decodesRule (pr O L)")
		(def F lr_white ((C class)) wff #"sxt_from sxt_tab C sxt_cr \/ C = sxt_space")
		(def F lr_inner ((C class)) wff
			#"(((C = lr_bang \/ sxt_from lr_dollar C lr_and) \/ (sxt_from sxt_star C sxt_plus \/ sxt_from sxt_minus C lr_colon)) \/ ((sxt_from lr_less C sxt_cZ \/ sxt_from lr_hat C sxt_under) \/ (sxt_letter C \/ C = lr_tilde))) \/ paLT lr_delete C")
		(def F lr_like ((C X class)) wff #"C = X \/ pAdd C u20 = X")
		(def F lr_unit ((L class) (dummy s c set)) wff #"E. s E. c (L = lp_c2 c s lm_nil /\ ((s = sxt_plus \/ s = sxt_minus) /\ lr_like c sxt_i))")
		(def F lr_pointed ((L class) (dummy s a b c set)) wff
			(flat #"E. s (L = lp_c2 lr_point s lm_nil /\ (s = sxt_plus \/ s = sxt_minus)) \/
				E. s E. a E. b E. c (L = lp_c3 lr_point c b (lp_c2 a s lm_nil) /\ ((s = sxt_plus \/ s = sxt_minus) /\
					(lr_like a sxt_i /\ (lr_like b sxt_n /\ lr_like c sxt_f) \/ lr_like a sxt_n /\ (lr_like b sxt_a /\ lr_like c sxt_n))))"))
		(def F lr_ten () class #"Tb0 (Tb1 (Tb0 u1))")
		(def F lr_number ((S N V class)) wff #"S = sxt_minus /\ lp_diff V mz N \/ ~ S = sxt_minus /\ lp_diff V N mz")
		(def F lr_quoteWord ((L class)) class #"lp_c3 sxt_q sxt_u sxt_o (lp_c2 sxt_t sxt_e L)")
		(def F lr_form ((L class)) class #"lp_sym (lp_c sxt_hash L)")
		(def F lt_quote () class #"lr_form (lr_quoteWord lm_nil)")
		(def F lt_lambda () class #"lr_form (lp_c3 lt_l sxt_a lt_m (lp_c3 lt_b lt_d sxt_a lm_nil))")
		(def F lt_if () class #"lr_form (lp_c2 sxt_i sxt_f lm_nil)")
		(def F lt_letrec () class #"lr_form (lp_c3 lt_l sxt_e sxt_t (lp_c3 lt_r sxt_e lt_c lm_nil))")
		(def F lt_seq () class #"lr_form (lp_c3 sxt_s sxt_e sxt_q lm_nil)")
		(def F lt_letWord () class #"lr_form (lp_c3 lt_l sxt_e sxt_t lm_nil)")
		(def F lr_isForm ((V class)) wff #"((V = lt_quote \/ V = lt_lambda) \/ (V = lt_if \/ V = lt_letrec)) \/ (V = lt_seq \/ V = lt_letWord)")
		(def F lr_radix ((C B class)) wff #"(C = lt_b /\ B = u2 \/ C = sxt_o /\ B = u8) \/ (C = lt_d /\ B = lr_ten \/ C = sxt_x /\ B = u10)")
		(def F lr_digitsRule ((B class) (dummy i y n m c v l set)) class
			(flat #"relationClass i y (E. n y = pr (pr n lm_nil) n \/
				E. n E. m E. c E. v E. l ((pr (pr (pAdd (pMul B n) v) l) m e. i /\ (sxt_digit u10 c v /\ paLT v B)) /\ y = pr (pr n (lp_c c l)) m))"))
		(def F lr_digits ((B L N class)) wff #"~ L = lm_nil /\ sx_ind (lr_digitsRule B) (pr (pr mz L) N)")
		(def F lr_hashed ((L V class) (dummy b c k l n s set)) wff
			(flat #"(L = lp_c sxt_t lm_nil \/ L = lp_c2 sxt_t lt_r (lp_c2 sxt_u sxt_e lm_nil)) /\ V = lp_true \/
				(L = lp_c sxt_f lm_nil \/ L = lp_c3 sxt_f sxt_a lt_l (lp_c2 sxt_s sxt_e lm_nil)) /\ V = lm_false \/
				V = lr_form L /\ lr_isForm V \/
				E. b E. c E. k E. l E. n E. s ((L = lp_c c k /\ lr_radix c b) /\
					((k = l /\ s = sxt_plus \/ k = lp_c s l /\ (s = sxt_plus \/ s = sxt_minus)) /\ (lr_digits b l n /\ lr_number s n V)))"))
		(def F lr_none () class #"mz")
		(def F lr_sign ((S class)) class #"pr u1 S")
		(def F lr_num ((S N class)) class #"pr u2 (pr S N)")
		(def F lr_word ((L class)) class #"pr (Tb1 u2) L")
		(def F lr_dot () class #"pr (Tb0 (Tb1 u1)) mz")
		(def F lr_comma () class #"pr (Tb1 (Tb1 u1)) mz")
		(def F lr_hash () class #"pr u8 mz")
		(def F lr_line () class #"pr (Tb1 u4) mz")
		(def F lr_block ((C class)) class #"pr (Tb0 (Tb1 u2)) C")
		(def F lr_text ((W L class)) class #"pr (Tb1 (Tb1 u2)) (pr W L)")
		(def F lr_escape ((W L class)) class #"pr (Tb0 (Tb0 (Tb1 u1))) (pr W L)")
		(def F lr_escapeX ((W L class)) class #"pr (Tb1 (Tb0 (Tb1 u1))) (pr W L)")
		(def F lr_escapeN ((W L N class)) class #"pr (Tb0 (Tb1 (Tb1 u1))) (pr (pr W L) N)")
		(def F lr_skip ((L class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) L")
		(def F lr_raw ((L class)) class #"pr u10 L")
		(def F lr_char () class #"pr (Tb1 u8) mz")
		(def F lr_named ((L class)) class #"pr (Tb0 (Tb1 u4)) L")
		(def F lr_const ((L class)) class #"pr (Tb1 (Tb1 u4)) L")
		(def F lr_turn ((A B W class)) class #"pr (Tb0 (Tb1 (Tb1 u2))) (pr (pr A B) W)")
		(def F lr_give ((V class)) class #"pr (Tb1 (Tb1 (Tb1 u2))) V")
		(def F lr_made ((W B V class) (dummy o s set)) wff
			(flat #"(W = mz /\ V = B \/ W = lr_bar /\ V = lp_sym B) \/ (W = sxt_hash /\ lr_hashed B V \/
				E. o E. s (lp_octets o s /\ (W = lr_double /\ (lp_decodes o B /\ V = lp_utf8 s) \/ W = lt_c8 /\ (o = B /\ V = lp_bytes s))))"))
		(def F lr_open ((W A class)) class #"pr mz (pr W A)")
		(def F lr_tail ((A class)) class #"pr u1 A")
		(def F lr_shut ((A D class)) class #"pr u2 (pr A D)")
		(def F lr_mark ((X class)) class #"pr (Tb1 u1) X")
		(def F lr_quote () class #"lp_sym (lr_quoteWord lm_nil)")
		(def F lr_quasi () class #"lp_sym (lp_c3 sxt_q sxt_u sxt_a (lp_c2 sxt_s sxt_i (lr_quoteWord lm_nil)))")
		(def F lr_unquote () class #"lp_sym (lp_c2 sxt_u sxt_n (lr_quoteWord lm_nil))")
		(def F lr_splicing () class
			#"lp_sym (lp_c2 sxt_u sxt_n (lr_quoteWord (lp_c3 sxt_minus sxt_s lt_p (lp_c3 lt_l sxt_i lt_c (lp_c3 sxt_i sxt_n lt_g lm_nil)))))")
		(def F lr_character ((L V class)) wff
			(flat #"L = lp_c V lm_nil \/
				L = lp_c2 lt_l lt_l (lp_c2 sxt_u sxt_n lm_nil) /\ V = mz \/
				L = lp_c2 lt_m lt_r (lp_c3 sxt_a lt_l sxt_a lm_nil) /\ V = Tb1 (Tb1 u1) \/
				L = lp_c3 sxt_e lt_c sxt_a (lp_c3 lt_p sxt_s lt_k (lp_c3 lt_c sxt_a lt_b lm_nil)) /\ V = u8 \/
				L = lp_c3 lt_b sxt_a sxt_t lm_nil /\ V = sxt_tab \/
				L = lp_c3 sxt_e sxt_n sxt_i (lp_c lt_l (lp_c3 lt_w sxt_e sxt_n lm_nil)) /\ V = sxt_lf \/
				L = lp_c3 sxt_n lt_r sxt_u (lp_c3 sxt_t sxt_e lt_r lm_nil) /\ V = sxt_cr \/
				L = lp_c3 sxt_e lt_p sxt_a (lp_c3 lt_c sxt_s sxt_e lm_nil) /\ V = Tb1 (Tb1 (Tb0 (Tb1 u1))) \/
				L = lp_c2 sxt_e lt_c (lp_c3 sxt_a lt_p sxt_s lm_nil) /\ V = sxt_space \/
				L = lp_c3 sxt_e sxt_t sxt_e (lp_c3 lt_l sxt_e lt_d lm_nil) /\ V = lr_delete"))
		(def F lr_escaped ((C V class)) wff
			(flat #"(((C = sxt_a /\ V = Tb1 (Tb1 u1) \/ C = lt_b /\ V = u8) \/ (C = sxt_t /\ V = sxt_tab \/ C = sxt_n /\ V = sxt_lf)) \/ C = lt_r /\ V = sxt_cr) \/
				((C = lr_double \/ C = lr_escapes) \/ C = lr_bar) /\ V = C"))
		(def F lr_takeOpen ((C K N J class) (dummy w a d k set)) wff
			(flat #"(lr_white C /\ N = lr_none) /\ J = K \/
				(C = sxt_open /\ N = lr_none) /\ J = pr (lr_open mz lm_nil) K \/
				C = sxt_close /\ (E. w E. a E. k ((K = pr (lr_open w a) k /\ ~ w = u1) /\ (N = lr_turn a lm_nil w /\ J = k)) \/
					E. a E. d E. k (K = pr (lr_shut a d) k /\ (N = lr_turn a d mz /\ J = k))) \/
				(C = sxt_tick /\ N = lr_none) /\ J = pr (lr_mark lr_quote) K \/
				(C = sxt_back /\ N = lr_none) /\ J = pr (lr_mark lr_quasi) K \/
				(C = sxt_comma /\ N = lr_comma) /\ J = K \/
				((C = lr_double \/ C = lr_bar) /\ N = lr_text C lm_nil) /\ J = K \/
				(C = sxt_hash /\ N = lr_hash) /\ J = K \/
				E. d (sxt_digit lr_ten C d /\ N = lr_num sxt_plus d) /\ J = K \/
				((C = sxt_plus \/ C = sxt_minus) /\ N = lr_sign C) /\ J = K \/
				(C = lr_point /\ N = lr_dot) /\ J = K \/
				((lr_inner C /\ ~ (sxt_decimal C \/ (C = sxt_plus \/ sxt_from sxt_minus C lr_point))) /\ N = lr_word (lp_c C lm_nil)) /\ J = K"))
		(def F lr_takeWord ((C M N class) (dummy s n d l set)) wff
			(flat #"E. s (M = lr_sign s /\ (E. d (sxt_digit lr_ten C d /\ N = lr_num s d) \/
					(lr_inner C /\ ~ sxt_decimal C) /\ N = lr_word (lp_c2 C s lm_nil))) \/
				E. s E. n (M = lr_num s n /\ E. d (sxt_digit lr_ten C d /\ N = lr_num s (pAdd (pMul lr_ten n) d))) \/
				E. l (M = lr_word l /\ ((lr_inner C /\ ~ (sxt_decimal C /\ lr_pointed l)) /\ N = lr_word (lp_c C l))) \/
				M = lr_dot /\ ((lr_inner C /\ ~ sxt_decimal C) /\ N = lr_word (lp_c2 C lr_point lm_nil))"))
		(def F lr_opensOctets ((C L class)) wff #"C = sxt_open /\ L = lp_c2 lt_c8 sxt_u lm_nil")
		(def F lr_takeHash ((C M K N J class) (dummy d l set)) wff
			(flat #"(M = lr_comma /\ C = lr_at) /\ (N = lr_none /\ J = pr (lr_mark lr_splicing) K) \/
				E. l (M = lr_const l /\ lr_opensOctets C l) /\ (N = lr_none /\ J = pr (lr_open lt_c8 lm_nil) K) \/
				J = K /\ (
					M = lr_hash /\ (
						((C = sxt_space /\ N = lr_line \/ sxt_lineEnd C /\ N = lr_none) \/ (C = lr_bar /\ N = lr_block mz \/ C = lr_escapes /\ N = lr_char)) \/
							(C = lr_double /\ N = lr_raw lm_nil \/ sxt_letter C /\ N = lr_const (lp_c C lm_nil))) \/
					M = lr_line /\ (sxt_lineEnd C /\ N = lr_none \/ ~ sxt_lineEnd C /\ N = lr_line) \/
					E. d (M = lr_block d /\ (~ (C = lr_bar /\ d = sxt_hash) /\
						((C = sxt_hash /\ d = lr_bar) /\ N = lr_none \/ ~ (C = sxt_hash /\ d = lr_bar) /\ N = lr_block C))) \/
					E. l (M = lr_const l /\ (lr_inner C /\ N = lr_const (lp_c C l))) \/
					M = lr_char /\ N = lr_named (lp_c C lm_nil) \/
					E. l (M = lr_named l /\ (lr_inner C /\ N = lr_named (lp_c C l))))"))
		(def F lr_takeText ((C M N class) (dummy w l n d v set)) wff
			(flat #"E. w E. l (M = lr_text w l /\ (C = w /\ N = lr_turn l lm_nil w \/ (~ C = w /\ C = lr_escapes) /\ N = lr_escape w l \/
					(~ C = w /\ ~ C = lr_escapes) /\ N = lr_text w (lp_c C l))) \/
				E. w E. l (M = lr_escape w l /\ (E. v (lr_escaped C v /\ N = lr_text w (lp_c v l)) \/ C = sxt_x /\ N = lr_escapeX w l \/
					(lr_white C /\ w = lr_double) /\ N = lr_skip l)) \/
				E. w E. l (M = lr_escapeX w l /\ E. d (sxt_digit u10 C d /\ N = lr_escapeN w l d)) \/
				E. w E. l E. n (M = lr_escapeN w l n /\ (E. d (sxt_digit u10 C d /\ N = lr_escapeN w l (pAdd (pMul u10 n) d)) \/
					(C = lr_semicolon /\ lp_scalar n) /\ N = lr_text w (lp_c n l))) \/
				E. l (M = lr_skip l /\ (lr_white C /\ N = lr_skip l)) \/
				E. l (M = lr_raw l /\ (C = lr_double /\ N = lr_turn l lm_nil lr_double \/ ~ C = lr_double /\ N = lr_raw (lp_c C l)))"))
		(def F lr_take ((C M K N J class)) wff
			#"(M = lr_none /\ lr_takeOpen C K N J \/ lr_takeWord C M N /\ J = K) \/ (lr_takeHash C M K N J \/ lr_takeText C M N /\ J = K)")
		(def F lr_stay ((C M K N J class) (dummy s n l v a b k set)) wff
			(flat #"E. l (M = lr_skip l /\ (~ lr_white C /\ N = lr_text lr_double l)) /\ J = K \/
				(M = lr_comma /\ ~ C = lr_at) /\ (N = lr_none /\ J = pr (lr_mark lr_unquote) K) \/
				~ lr_inner C /\ (
					J = K /\ (
						E. s (M = lr_sign s /\ N = lr_give (lp_sym (lp_c s lm_nil))) \/
						E. s E. n E. v (M = lr_num s n /\ (lr_number s n v /\ N = lr_give v)) \/
						E. l (M = lr_word l /\ (~ lr_unit l /\ N = lr_turn l lm_nil lr_bar)) \/
						E. l (M = lr_const l /\ (~ lr_opensOctets C l /\ N = lr_turn l lm_nil sxt_hash)) \/
						E. l E. v (M = lr_named l /\ (lr_character l v /\ N = lr_give (lp_nat v)))) \/
					E. a E. b E. k ((M = lr_dot /\ K = pr (lr_open mz (lm_pair b a)) k) /\ (N = lr_none /\ J = pr (lr_tail (lm_pair b a)) k)))"))
		(def F lr_alone ((M K N J class) (dummy a b c w v x k set)) wff
			(flat #"E. a E. b E. c E. w (M = lr_turn (lm_pair c a) b w /\ (N = lr_turn a (lm_pair c b) w /\ J = K)) \/
				E. b E. w E. v (M = lr_turn lm_nil b w /\ (lr_made w b v /\ (N = lr_give v /\ J = K))) \/
				E. v E. k (M = lr_give v /\ (
					E. x (K = pr (lr_mark x) k /\ (N = lr_give (lp_two x v) /\ J = k)) \/
					E. w E. a (K = pr (lr_open w a) k /\ (N = lr_none /\ J = pr (lr_open w (lm_pair v a)) k)) \/
					E. a (K = pr (lr_tail a) k /\ (N = lr_none /\ J = pr (lr_shut a v) k))))"))
		(def F lr_at3 ((L M K class)) class #"pr L (pr M K)")
		(def F lr_step ((dummy x y c l r m k n j a set)) class
			(flat #"relationClass x y (
				E. l E. m E. k E. n E. j (x = lr_at3 l m k /\ (
					E. c E. r (lp_rune c l r /\ (lr_take c m k n j /\ y = lr_at3 r n j \/ lr_stay c m k n j /\ y = lr_at3 l n j)) \/
					lr_alone m k n j /\ y = lr_at3 l n j)) \/
				E. a (x = lr_at3 lm_nil lr_none (pr (lr_open u1 a) mz) /\ y = lr_at3 lm_nil (lr_turn a lm_nil mz) mz))"))
		(def F lr_reads ((I D class) (dummy l s t n set)) wff
			(flat #"x_seq I /\ E. l (lp_octets l (io_cat I (bytes_one sxt_lf)) /\ E. s E. t E. n (
				(s = lr_at3 l lr_none (pr (lr_open u1 lm_nil) mz) /\ t = lr_at3 lm_nil (lr_give D) mz) /\ foldVal s lr_step n t))"))))
