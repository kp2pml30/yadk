(define-library (frontend lisp source primitives)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source machine) F) frontend/lisp/source/machine:)
		(prefix (only (model linux io) F) model/linux/io:)
		(prefix (only (model yair bottom int) F) model/yair/bottom/int:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/primitives"))
		(import-unit F frontend/lisp/source/machine:F)
		(import-unit F model/linux/io:F)
		(import-unit F model/yair/bottom/int:F)
		(def F lp_diff ((Z A B class) (dummy n set)) wff
			#"(pNat A /\ pNat B) /\ E. n (finiteNat n /\ (Z = lp_nat n /\ A = pAdd B n \/ Z = lp_neg n /\ B = pAdd A (ms n)))")
		(def F lp_isInt ((Z class) (dummy a b set)) wff #"E. a E. b lp_diff Z a b")
		(def F lp_isProc ((F class) (dummy x set)) wff #"E. x (F = pr (Tb1 u1) x \/ F = pr (Tb1 u2) x \/ F = pr (Tb0 (Tb1 u1)) x)")
		(def F lp_says ((V class) (A wff)) wff #"V = lp_true /\ A \/ V = lm_false /\ ~ A")
		(def F lp_small ((X class) (dummy n set)) wff
			#"((X = lm_nil \/ (X = lm_false \/ X = lp_true)) \/ E. n X = lp_sym n) \/ E. n (paLT n u20000000 /\ (X = lp_nat n \/ X = lp_neg n))")
		(def F lp_divides ((Q R X Y class) (dummy a b m p q r s set)) wff
			#"E. a E. b E. m E. p E. q E. r E. s (((lp_diff X a b /\ (a = mz \/ b = mz)) /\ (a = pAdd (pMul m p) r /\ b = pAdd (pMul m q) s)) /\ (((paLT r m /\ paLT s m) /\ lp_diff R r s) /\ (lp_diff Y m mz /\ lp_diff Q p q \/ lp_diff Y mz m /\ lp_diff Q q p)))")
		(def F lp_octetsRule ((dummy i y b l s set)) class
			#"relationClass i y (y = pr lm_nil bytes_empty \/ E. b E. l E. s ((pr l s e. i /\ word_below word_mod8 b) /\ y = pr (lm_pair (lp_nat b) l) (seq_cons b s)))")
		(def F lp_octets ((L S class)) wff #"sx_ind lp_octetsRule (pr L S)")
		(def F lp_cons () class #"mz")
		(def F lp_car () class #"u1")
		(def F lp_cdr () class #"u2")
		(def F lp_isNull () class #"Tb1 u1")
		(def F lp_isPair () class #"u4")
		(def F lp_eq () class #"Tb1 u2")
		(def F lp_add () class #"Tb0 (Tb1 u1)")
		(def F lp_sub () class #"Tb1 (Tb1 u1)")
		(def F lp_mul () class #"u8")
		(def F lp_quotient () class #"Tb1 u4")
		(def F lp_remainder () class #"Tb0 (Tb1 u2)")
		(def F lp_equal () class #"Tb1 (Tb1 u2)")
		(def F lp_less () class #"Tb0 (Tb0 (Tb1 u1))")
		(def F lp_isInteger () class #"Tb1 (Tb0 (Tb1 u1))")
		(def F lp_isSymbol () class #"Tb0 (Tb1 (Tb1 u1))")
		(def F lp_isBoolean () class #"Tb1 (Tb1 (Tb1 u1))")
		(def F lp_isProcedure () class #"u10")
		(def F lp_isBytes () class #"Tb1 u8")
		(def F lp_ofList () class #"Tb0 (Tb1 u4)")
		(def F lp_length () class #"Tb1 (Tb1 u4)")
		(def F lp_at () class #"Tb0 (Tb0 (Tb1 u2))")
		(def F lp_isTyped () class #"Tb1 (Tb0 (Tb1 u2))")
		(def F lp_type () class #"Tb0 (Tb1 (Tb1 u2))")
		(def F lp_typeName () class #"Tb1 (Tb1 (Tb1 u2))")
		(def F lp_inner () class #"Tb0 (Tb0 (Tb0 (Tb1 u1)))")
		(def F lp_error () class #"Tb1 (Tb0 (Tb0 (Tb1 u1)))")
		(def F lp_shl () class #"Tb0 (Tb1 (Tb0 (Tb1 u1)))")
		(def F lp_shr () class #"Tb1 (Tb1 (Tb0 (Tb1 u1)))")
		(def F lp_band () class #"Tb0 (Tb0 (Tb1 (Tb1 u1)))")
		(def F lp_bior () class #"Tb1 (Tb0 (Tb1 (Tb1 u1)))")
		(def F lp_bxor () class #"Tb0 (Tb1 (Tb1 (Tb1 u1)))")
		(def F lp_nameOf () class #"Tb1 (Tb1 (Tb1 (Tb1 u1)))")
		(def F lp_symbolOf () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb0 u1))))")
		(def F lp_unary ((N X V class) (dummy y n set)) wff
			(flat #"N = lp_car /\ E. y X = lm_pair V y \/
				N = lp_cdr /\ E. y X = lm_pair y V \/
				N = lp_isNull /\ lp_says V (X = lm_nil) \/
				N = lp_isPair /\ lp_says V (E. y E. n X = lm_pair y n) \/
				N = lp_isInteger /\ lp_says V (lp_isInt X) \/
				N = lp_isSymbol /\ lp_says V (E. n X = lp_sym n) \/
				N = lp_isBoolean /\ lp_says V (X = lp_true \/ X = lm_false) \/
				N = lp_isProcedure /\ lp_says V (lp_isProc X) \/
				N = lp_isBytes /\ lp_says V (E. n X = lp_bytes n) \/
				N = lp_ofList /\ E. y (lp_octets X y /\ V = lp_bytes y) \/
				N = lp_length /\ E. y E. n (X = lp_bytes y /\ (bytes_seq y n /\ V = lp_nat n)) \/
				N = lp_isTyped /\ lp_says V (E. y E. n X = lp_typed y n) \/
				N = lp_typeName /\ E. y X = lp_typed V y \/
				N = lp_inner /\ E. y X = lp_typed y V"))
		(def F lp_binary ((N X Y V class) (dummy y n b set)) wff
			(flat #"N = lp_cons /\ V = lm_pair X Y \/
				N = lp_eq /\ lp_says V (X = Y /\ lp_small X) \/
				N = lp_at /\ E. y E. n E. b ((X = lp_bytes y /\ Y = lp_nat n) /\ ((x_seq y /\ bytes_at y n b) /\ V = lp_nat b)) \/
				N = lp_type /\ E. n (X = lp_sym n /\ V = lp_typed X Y)"))
		(def F lp_arith ((N X Y V class) (dummy a b c d r set)) wff
			(flat #"E. a E. b E. c E. d ((lp_diff X a b /\ lp_diff Y c d) /\ (
					N = lp_add /\ lp_diff V (pAdd a c) (pAdd b d) \/
					N = lp_sub /\ lp_diff V (pAdd a d) (pAdd b c) \/
					N = lp_mul /\ lp_diff V (pAdd (pMul a c) (pMul b d)) (pAdd (pMul a d) (pMul b c)) \/
					N = lp_equal /\ lp_says V (X = Y) \/
					N = lp_less /\ lp_says V (paLT (pAdd a d) (pAdd b c)))) \/
				E. r (N = lp_quotient /\ lp_divides V r X Y \/ N = lp_remainder /\ lp_divides r V X Y)"))
		(def F lp_scaled ((V X K R class) (dummy a b set)) wff
			#"E. a E. b (lp_diff X a b /\ lp_diff V (pAdd (pMul a (pow2 K)) R) (pMul b (pow2 K)))")
		(def F lp_bit ((X I class) (dummy n set)) wff
			#"E. n (finiteNat n /\ (X = lp_nat n /\ yb_bit n I \/ X = lp_neg n /\ ~ yb_bit n I))")
		(def F lp_bits ((N X Y V class) (dummy n r i set)) wff
			(flat #"N = lp_shl /\ E. n ((finiteNat n /\ Y = lp_nat n) /\ lp_scaled V X n mz) \/
				N = lp_shr /\ E. n E. r ((finiteNat n /\ Y = lp_nat n) /\ (word_below (pow2 n) r /\ lp_scaled X V n r)) \/
				((lp_isInt X /\ lp_isInt Y) /\ lp_isInt V) /\ (
					N = lp_band /\ A. i (finiteNat i -> (lp_bit V i <-> lp_bit X i /\ lp_bit Y i)) \/
					N = lp_bior /\ A. i (finiteNat i -> (lp_bit V i <-> lp_bit X i \/ lp_bit Y i)) \/
					N = lp_bxor /\ A. i (finiteNat i -> (lp_bit V i <-> ~ (lp_bit X i <-> lp_bit Y i))))"))
		(def F lp_pure ((N A V class) (dummy x y set)) wff
			#"E. x (A = lm_one x /\ lp_unary N x V) \/ E. x E. y (A = lp_two x y /\ (lp_binary N x y V \/ lp_arith N x y V \/ lp_bits N x y V))")
		(def F lp_table ((dummy n y a e v w s k set)) class
			(flat #"relationClass n y (E. a E. e E. v (y = pr a (pr e v) /\ (
				e = mz /\ E. w (v = lm_one w /\ lp_pure n a w) \/
				(n = lp_error /\ v = mz) /\ E. s E. k ((a = lm_one (lp_utf8 s) /\ bytes_seq s k) /\ e = lm_err s))))"))
		(def F lm_out ((S T class)) class #"pr u2 (pr S T)")
		(def F lm_in ((S class)) class #"pr (Tb1 u1) S")
		(def F lm_inFailed () class #"pr (Tb1 u2) mz")
		(def F lm_asked ((N X V class)) class #"pr (Tb0 (Tb1 u1)) (pr N (pr X V))")
		(def F lm_exit ((C class)) class #"pr (Tb1 (Tb1 u1)) C")
		(def F lp_failed ((V class) (dummy x set)) wff
			(flat #"E. x (V = lp_two ln_err x /\ (((x = ln_none \/ x = ln_exists) \/ (x = ln_denied \/ x = ln_kind)) \/
				((x = ln_full \/ x = ln_closed) \/ (x = ln_memory \/ x = ln_io))))"))
		(def F lp_isFile ((F class) (dummy n set)) wff #"E. n (F = lp_nat n /\ paLT n (Tb1 u1) \/ F = lp_file n)")
		(def F lp_isDir ((F class) (dummy n set)) wff #"E. n (F = lp_nat n \/ F = lp_file n)")
		(def F lp_part ((F P S class)) class #"lm_pair F (lp_two (lp_nat P) (lp_bytes S))")
		(def F lp_opens ((M D S class)) class #"lm_pair (lp_nat M) (lp_two D (lp_bytes S))")
		(def F lp_place ((F M Z class)) class #"lm_pair F (lp_two (lp_nat M) Z)")
		(def F lp_gives ((N X V class) (dummy f p s k n set)) wff
			(flat #"N = ln_put /\ E. f E. p E. s E. k E. n (((X = lp_part f p s /\ lp_isFile f) /\ (bytes_seq s k /\ paLT p k)) /\
					((V = lp_nat n /\ finiteNat n) /\ (paLT mz n /\ ~ paLT k (pAdd p n)))) \/
				N = ln_get /\ E. f E. n E. s E. k (((X = lp_two f (lp_nat n) /\ lp_isFile f) /\ (paLT mz n /\ finiteNat n)) /\
					(V = lp_bytes s /\ (bytes_seq s k /\ ~ paLT n k))) \/
				N = ln_open /\ E. p E. f E. s E. k E. n (((X = lp_opens p f s /\ paLT p (Tb0 (Tb1 u1))) /\ (lp_isDir f /\ bytes_seq s k)) /\
					(V = lp_file n /\ finiteNat n)) \/
				N = ln_seek /\ E. f E. p E. s E. k E. n (((X = lp_place f p s /\ lp_isFile f) /\
					(paLT p (Tb1 u1) /\ (finiteNat k /\ (s = lp_nat k \/ s = lp_neg k)))) /\ (V = lp_nat n /\ finiteNat n)) \/
				N = ln_close /\ (E. n X = lm_one (lp_file n) /\ V = lm_nil)"))
		(def F lp_operation ((N A E V class) (dummy s t k n v w set)) wff
			(flat #"N = ln_write /\ E. s E. k E. t (((A = lm_one (lp_bytes s) /\ bytes_seq s k) /\ (E = lm_out s t /\ io_starts s t)) /\
					(t = s /\ V = lm_one (lp_ok lm_nil) \/ ~ t = s /\ V = lm_one lp_errIo)) \/
				N = ln_read /\ E. n ((A = lm_one (lp_nat n) /\ (paLT mz n /\ finiteNat n)) /\ (E = lm_inFailed /\ V = lm_one lp_errIo \/
					E. s E. k ((bytes_seq s k /\ ~ paLT n k) /\ (E = lm_in s /\ V = lm_one (lp_ok (lp_bytes s)))))) \/
				(N = ln_fail /\ V = mz) /\ E. s E. k ((A = lm_one (lp_utf8 s) /\ bytes_seq s k) /\ E = lm_err s) \/
				E. v E. w ((lp_gives N A v /\ (w = lp_ok v \/ lp_failed w)) /\ (E = lm_asked N A w /\ V = lm_one w)) \/
				(N = ln_exit /\ V = mz) /\ E. n ((A = lm_one (lp_nat n) /\ (paLT n (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) /\ ~ n = u2)) /\ E = lm_exit n)"))
		(def F lp_operations ((dummy n y a e v set)) class
			#"relationClass n y (E. a E. e E. v (y = pr a (pr e v) /\ lp_operation n a e v))")))
