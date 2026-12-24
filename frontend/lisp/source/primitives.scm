(define-library (frontend lisp source primitives)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp source machine) F) frontend/lisp/source/machine:)
		(prefix (only (model linux io) F) model/linux/io:)
		(prefix (only (frontend sx text grammar) F) frontend/sx/text/grammar:))
	(export F flat)
	(begin
		# a formula written on more lines, without its tabs, which are no white space in MM0
		(define (flat s) (list->string (remove (λ (c) (eq? c #\tab)) (string->list s))))
		(define F (unit "frontend/lisp/source/primitives"))
		(import-unit F frontend/lisp/source/machine:F)
		(import-unit F model/linux/io:F)
		(import-unit F frontend/sx/text/grammar:F)
		(def F lp_true () class #"pr (Tb1 (Tb1 u1)) mz")
		(def F lp_nat ((N class)) class #"pr u8 N")
		(def F lp_neg ((N class)) class #"pr (Tb1 u4) N")
		(def F lp_sym ((L class)) class #"pr (Tb0 (Tb1 u2)) L")
		(def F lp_sys () class #"pr (Tb1 (Tb1 u2)) mz")
		(def F lp_rat ((Z M class)) class #"pr (Tb0 (Tb0 (Tb1 u1))) (pr Z M)")
		(def F lp_str ((L class)) class #"pr (Tb1 (Tb0 (Tb1 u1))) L")
		(def F lp_vec ((L class)) class #"pr (Tb0 (Tb1 (Tb1 u1))) L")
		(def F lp_record ((T G class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr T G)")
		(def F lp_two ((V W class)) class #"lm_pair V (lm_one W)")
		(def F lp_c ((C L class)) class #"lm_pair (lp_nat C) L")
		(def F lp_c2 ((A B L class)) class #"lp_c A (lp_c B L)")
		(def F lp_c3 ((A B C L class)) class #"lp_c A (lp_c2 B C L)")
		(def F lp_diff ((Z A B class) (dummy n set)) wff
			#"(pNat A /\ pNat B) /\ E. n (finiteNat n /\ (Z = lp_nat n /\ A = pAdd B n \/ Z = lp_neg n /\ B = pAdd A (ms n)))")
		(def F lp_isInt ((Z class) (dummy a b set)) wff #"E. a E. b lp_diff Z a b")
		(def F lp_ratio ((Z Q A B M class) (dummy a b set)) wff
			#"(pNat Q /\ ~ Q = mz) /\ E. a E. b (lp_diff Z a b /\ pAdd (pMul a M) (pMul B Q) = pAdd (pMul b M) (pMul A Q))")
		(def F lp_num ((V A B M class) (dummy z q y p set)) wff
			#"((pNat A /\ pNat B) /\ (pNat M /\ ~ M = mz)) /\ E. z E. q ((lp_ratio z q A B M /\ A. y A. p (lp_ratio y p A B M -> ~ paLT p q)) /\ (q = u1 /\ V = z \/ ~ q = u1 /\ V = lp_rat z q))")
		(def F lp_isNum ((V class) (dummy a b m set)) wff #"E. a E. b E. m lp_num V a b m")
		(def F lp_parts ((X A B M class) (dummy z set)) wff
			#"(A = mz \/ B = mz) /\ (lp_diff X A B /\ M = u1 \/ E. z (X = lp_rat z M /\ lp_diff z A B))")
		(def F lp_isProc ((F class) (dummy x set)) wff
			#"E. x ((F = pr (Tb1 u1) x \/ F = pr u4 x) \/ (F = pr (Tb1 u2) x \/ F = pr (Tb0 (Tb1 u1)) x))")
		(def F lp_says ((V class) (A wff)) wff #"V = lp_true /\ A \/ V = lm_false /\ ~ A")
		(def F lp_small ((X class) (dummy n set)) wff
			#"(((X = lm_nil \/ X = lm_false) \/ (X = lp_true \/ X = lp_sys)) \/ E. n X = lp_sym n) \/ E. n (X = lp_nat n /\ paLT n u1000000 \/ X = lp_neg n /\ paLT (ms n) u1000000)")
		(def F lp_same ((V X Y class) (A wff)) wff #"V = lp_true /\ X = Y \/ V = lm_false /\ ~ (X = Y /\ A)")
		(def F lp_divides ((Q R X Y class) (dummy a b m p q r s set)) wff
			#"E. a E. b E. m E. p E. q E. r E. s (((lp_diff X a b /\ (a = mz \/ b = mz)) /\ (a = pAdd (pMul m p) r /\ b = pAdd (pMul m q) s)) /\ (((paLT r m /\ paLT s m) /\ lp_diff R r s) /\ (lp_diff Y m mz /\ lp_diff Q p q \/ lp_diff Y mz m /\ lp_diff Q q p)))")
		(def F lp_cons () class #"mz")
		(def F lp_car () class #"u1")
		(def F lp_cdr () class #"u2")
		(def F lp_isNull () class #"Tb1 u1")
		(def F lp_isPair () class #"u4")
		(def F lp_eq () class #"Tb1 u2")
		(def F lp_eqv () class #"Tb0 (Tb1 u1)")
		(def F lp_add () class #"Tb1 (Tb1 u1)")
		(def F lp_sub () class #"u8")
		(def F lp_mul () class #"Tb1 u4")
		(def F lp_quotient () class #"Tb0 (Tb1 u2)")
		(def F lp_remainder () class #"Tb1 (Tb1 u2)")
		(def F lp_equal () class #"Tb0 (Tb0 (Tb1 u1))")
		(def F lp_less () class #"Tb1 (Tb0 (Tb1 u1))")
		(def F lp_isInteger () class #"Tb0 (Tb1 (Tb1 u1))")
		(def F lp_isSymbol () class #"Tb1 (Tb1 (Tb1 u1))")
		(def F lp_isBoolean () class #"u10")
		(def F lp_isProcedure () class #"Tb1 u8")
		(def F lp_error () class #"Tb0 (Tb1 u4)")
		(def F lp_exit () class #"Tb1 (Tb1 u4)")
		(def F lp_write () class #"Tb0 (Tb0 (Tb1 u2))")
		(def F lp_read () class #"Tb1 (Tb0 (Tb1 u2))")
		(def F lp_unary ((N X V class) (dummy y n set)) wff
			#"N = lp_car /\ E. y X = lm_pair V y \/ N = lp_cdr /\ E. y X = lm_pair y V \/ N = lp_isNull /\ lp_says V (X = lm_nil) \/ N = lp_isPair /\ lp_says V (E. y E. n X = lm_pair y n) \/ N = lp_isInteger /\ lp_says V (lp_isInt X) \/ N = lp_isSymbol /\ lp_says V (E. n X = lp_sym n) \/ N = lp_isBoolean /\ lp_says V (X = lp_true \/ X = lm_false) \/ N = lp_isProcedure /\ lp_says V (lp_isProc X)")
		(def F lp_binary ((N X Y V class)) wff
			#"N = lp_cons /\ V = lm_pair X Y \/ N = lp_eq /\ lp_same V X Y (lp_small X) \/ N = lp_eqv /\ lp_same V X Y (lp_small X \/ lp_isNum X)")
		(def F lp_arith ((N X Y V class) (dummy a b c d m n r set)) wff
			(flat #"E. a E. b E. m E. c E. d E. n ((lp_parts X a b m /\ lp_parts Y c d n) /\ (
					N = lp_add /\ lp_num V (pAdd (pMul a n) (pMul c m)) (pAdd (pMul b n) (pMul d m)) (pMul m n) \/
					N = lp_sub /\ lp_num V (pAdd (pMul a n) (pMul d m)) (pAdd (pMul b n) (pMul c m)) (pMul m n) \/
					N = lp_mul /\ lp_num V (pAdd (pMul a c) (pMul b d)) (pAdd (pMul a d) (pMul b c)) (pMul m n) \/
					N = lp_equal /\ lp_says V (X = Y) \/
					N = lp_less /\ lp_says V (paLT (pAdd (pMul a n) (pMul d m)) (pAdd (pMul b n) (pMul c m))))) \/
				E. r (N = lp_quotient /\ lp_divides V r X Y \/ N = lp_remainder /\ lp_divides r V X Y)"))
		(def F lp_maker ((T Q class)) class #"pr u1 (pr T Q)")
		(def F lp_tester ((T class)) class #"pr u2 (pr T mz)")
		(def F lp_getter ((T X class)) class #"pr (Tb1 u1) (pr T X)")
		(def F lp_fields ((N A V class) (dummy t q g x set)) wff
			(flat #"E. t (
				E. q E. g (N = lp_maker t q /\ (lm_binds q A mz g /\ V = lp_record t g)) \/
				E. x (N = lp_tester t /\ (A = lm_one x /\ lp_says V (E. g x = lp_record t g))) \/
				E. x E. g (N = lp_getter t x /\ (A = lm_one (lp_record t g) /\ pr x V e. g)))"))
		(def F lp_pure ((N A V class) (dummy x y set)) wff
			#"E. x (A = lm_one x /\ lp_unary N x V) \/ E. x E. y (A = lp_two x y /\ (lp_binary N x y V \/ lp_arith N x y V)) \/ lp_fields N A V")
		(def F lp_scalar ((C class)) wff
			#"paLT C (pAdd u100000 u10000) /\ ~ sxt_from (pAdd (pAdd u8000 u4000) (pAdd u1000 u800)) C (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))))))))))))")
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
		(def F lp_octetsRule ((dummy i y b l s set)) class
			#"relationClass i y (y = pr lm_nil bytes_empty \/ E. b E. l E. s ((pr l s e. i /\ word_below word_mod8 b) /\ y = pr (lm_pair (lp_nat b) l) (seq_cons b s)))")
		(def F lp_octets ((L S class)) wff #"sx_ind lp_octetsRule (pr L S)")
		(def F lm_ok () class #"pr mz mz")
		(def F lm_failed () class #"pr (Tb0 (Tb1 u1)) mz")
		(def F lm_out ((S T class)) class #"pr u2 (pr S T)")
		(def F lm_in ((S class)) class #"pr (Tb1 u1) S")
		(def F lm_inFailed () class #"pr (Tb1 u2) mz")
		(def F lp_effect ((N A E V class) (dummy x o s t n k w set)) wff
			#"(N = lp_error /\ V = mz) /\ E. x E. o E. s ((A = lm_one (lp_str x) /\ (lp_decodes o x /\ lp_octets o s)) /\ E = lm_err s) \/ (N = lp_exit /\ V = mz) /\ E. n ((A = lp_two lp_sys (lp_nat n) /\ word_below word_mod8 n) /\ (n = mz /\ E = lm_ok \/ ~ n = mz /\ E = lm_failed)) \/ N = lp_write /\ E. x E. s E. t E. w (((A = lp_two lp_sys x /\ lp_octets x s) /\ (E = lm_out s t /\ io_starts s t)) /\ (V = lm_one w /\ lp_says w (t = s))) \/ N = lp_read /\ E. n ((A = lp_two lp_sys (lp_nat n) /\ paLT mz n) /\ (E = lm_inFailed /\ V = lm_one lm_false \/ E. x E. s E. k ((bytes_seq s k /\ (finiteNat n /\ ~ paLT n k)) /\ ((E = lm_in s /\ V = lm_one x) /\ lp_octets x s))))")
		(def F lp_table ((dummy n y a e v w set)) class
			#"relationClass n y (E. a E. e E. v (y = pr a (pr e v) /\ (e = mz /\ E. w (v = lm_one w /\ lp_pure n a w) \/ lp_effect n a e v)))")
		(def F lm_world ((dummy a set)) class #"{a | a = lp_sys}")))
