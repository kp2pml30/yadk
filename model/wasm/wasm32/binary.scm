(define-library (model wasm wasm32 binary)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 machine) F) model/wasm/wasm32/machine:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/binary"))
		(import-unit F model/wasm/wasm32/machine:F)
		(def F wb_closed ((R class) (c i set) (dummy y set)) wff #"A. y (y es. c -> iterEdge i y R -> y es. i)")
		(def F wb_ind ((R X class) (dummy c x i set)) wff #"E. c E. x (x = X /\ (x es. c /\ A. i (wb_closed R c i -> x es. i)))")
		(def F wb_byte ((O B P class)) wff #"w32_hasAt O mz B /\ P = seq_drop O u1")
		(def F wb_x ((H L class)) class #"pAdd (pMul u10 H) L")
		(def F wb_3 () class #"Tb1 u1")
		(def F wb_5 () class #"Tb1 u2")
		(def F wb_6 () class #"Tb0 (Tb1 u1)")
		(def F wb_7 () class #"Tb1 (Tb1 u1)")
		(def F wb_9 () class #"Tb1 u4")
		(def F wb_a () class #"Tb0 (Tb1 u2)")
		(def F wb_b () class #"Tb1 (Tb1 u2)")
		(def F wb_c () class #"Tb0 (Tb0 (Tb1 u1))")
		(def F wb_d () class #"Tb1 (Tb0 (Tb1 u1))")
		(def F wb_e () class #"Tb0 (Tb1 (Tb1 u1))")
		(def F wb_f () class #"Tb1 (Tb1 (Tb1 u1))")

		# LEB128
		(def F wb_lebLast ((S N B X class) (dummy j set)) wff
			#"paLT B u80 /\ (S = mz /\ (paLT B (pow2 N) /\ X = B) \/ S = u1 /\ E. j ((finiteNat j /\ ms j = N) /\ ((paLT B u40 /\ paLT B (pow2 j)) /\ X = B \/ (~ paLT B u40 /\ ~ paLT (pAdd B (pow2 j)) u80) /\ pAdd X u80 = pAdd (pow2 N) B)))")
		(def F wb_lebRule ((dummy i y s n o x p b q j m set)) class
			#"relationClass i y (E. s E. n E. o E. x E. p E. b E. q (y = pr (pr s n) (pr o (pr x p)) /\ ((finiteNat n /\ finiteNat x) /\ wb_byte o b q) /\ (wb_lebLast s n b x /\ p = q \/ ~ paLT b u80 /\ E. j E. m (((finiteNat j /\ ~ j = mz) /\ pAdd j wb_7 = n) /\ (pr (pr s j) (pr q (pr m p)) e. i /\ pAdd x u80 = pAdd (pMul u80 m) b)))))")
		(def F wb_u ((N O X P class)) wff #"wb_ind wb_lebRule (pr (pr mz N) (pr O (pr X P)))")
		(def F wb_i ((N O X P class)) wff #"wb_ind wb_lebRule (pr (pr u1 N) (pr O (pr X P)))")

		# Lists and sections
		(def F wb_by ((bound o x p set) (A (wff o x p)) (O X P class)) wff #"E. o E. x E. p ((o = O /\ (x = X /\ p = P)) /\ A)")
		(def F wb_timesRule ((bound o x p set) (A (wff o x p)) (dummy i y n a b l q r set)) class
			#"relationClass i y (E. q y = pr mz (pr q (pr mz q)) \/ E. n E. a E. b E. l E. q E. r ((wb_by o x p A a b q /\ pr n (pr q (pr l r)) e. i) /\ y = pr (ms n) (pr a (pr (w32_cat b l) r))))")
		(def F wb_lists ((bound o x p set) (A (wff o x p)) (O X P class) (dummy n q set)) wff
			#"E. n E. q (wb_u u20 O n q /\ wb_ind (wb_timesRule o x p A) (pr n (pr q (pr X P))))")
		(def F wb_list ((bound o x p set) (A (wff o x p)) (O X P class) (dummy v set)) wff
			#"wb_lists o v p (E. x (v = bytes_one x /\ A)) O X P")
		(def F wb_sized ((bound o x p set) (A (wff o x p)) (O X P class) (dummy n q set)) wff
			#"E. n E. q (wb_u u20 O n q /\ (wb_by o x p A q X P /\ pAdd n (w32_len P) = w32_len q))")
		(def F wb_section ((bound o x p set) (N class) (A (wff o x p)) (O X P class) (dummy q set)) wff
			#"E. q (wb_byte O N q /\ wb_sized o x p A q X P)")
		(def F wb_name ((O X P class) (dummy o x p set)) wff #"wb_list o x p (wb_byte o x p /\ paLT x u80) O X P")
		(def F wb_valtype ((O X P class)) wff #"wb_byte O (wb_x wb_7 wb_f) P /\ X = u20 \/ wb_byte O (wb_x wb_7 wb_e) P /\ X = u40")
		(def F wb_functype ((O X P class) (dummy o x p a b q r set)) wff
			#"E. a E. b E. q E. r ((wb_byte O (wb_x wb_6 mz) q /\ wb_list o x p (wb_valtype o x p) q a r) /\ (wb_list o x p (wb_valtype o x p) r b P /\ X = w32_sig a b))")

		# Instructions
		(def F wb_plain ((B I class) (dummy o set)) wff
			#"(B = mz /\ I = w32_unreachable \/ B = wb_x wb_a wb_7 /\ I = w32_wrap \/ B = wb_x wb_a wb_d /\ I = w32_extendI32 mz) \/ (B = wb_x u4 wb_5 /\ I = w32_unop w32_op_eqz u20 \/ B = wb_x wb_5 mz /\ I = w32_unop w32_op_eqz u40) \/ E. o (finiteNat o /\ (~ paLT w32_op_ge_u o /\ (B = pAdd (wb_x u4 wb_6) o /\ I = w32_relop o u20 \/ B = pAdd (wb_x wb_5 u1) o /\ I = w32_relop o u40) \/ ~ paLT w32_op_rotr o /\ (B = pAdd (wb_x wb_6 wb_a) o /\ I = w32_binop o u20 \/ B = pAdd (wb_x wb_7 wb_c) o /\ I = w32_binop o u40)))")
		(def F wb_indexed ((B X I class)) wff
			#"(B = wb_x u2 mz /\ I = w32_localGet X \/ B = wb_x u2 u1 /\ I = w32_localSet X) \/ (B = wb_x u1 mz /\ I = w32_call X \/ B = wb_x u1 u2 /\ I = w32_returnCall X) \/ (B = wb_x u4 mz /\ X = mz) /\ I = w32_memoryGrow")
		(def F wb_access ((B A X I class)) wff
			#"B = wb_x u2 u8 /\ I = w32_load u20 u4 mz X A \/ B = wb_x u2 wb_9 /\ I = w32_load u40 u8 mz X A \/ B = wb_x wb_3 u1 /\ I = w32_load u40 u1 mz X A \/ B = wb_x wb_3 wb_6 /\ I = w32_storeInt u20 u4 X A \/ B = wb_x wb_3 wb_7 /\ I = w32_storeInt u40 u8 X A \/ B = wb_x wb_3 wb_c /\ I = w32_storeInt u40 u1 X A")
		(def F wb_instr ((O I P class) (dummy b q r x a set)) wff
			#"E. b E. q (wb_byte O b q /\ (wb_plain b I /\ P = q \/ E. x (wb_u u20 q x P /\ wb_indexed b x I) \/ E. x (b = wb_x u4 u1 /\ (wb_i u20 q x P /\ I = w32_const u20 x) \/ b = wb_x u4 u2 /\ (wb_i u40 q x P /\ I = w32_const u40 x)) \/ E. x E. r (b = wb_x u1 wb_3 /\ ((wb_u u20 q x r /\ wb_u u20 r mz P) /\ I = w32_returnCallIndirect x)) \/ E. a E. r E. x (((wb_u u20 q a r /\ paLT a u40) /\ wb_u u20 r x P) /\ wb_access b a x I)))")
		(def F wb_else () class #"wb_5")
		(def F wb_end () class #"wb_b")
		(def F wb_codeRule ((dummy i y z o p q r s t c d a b set)) class
			#"relationClass i y (E. z E. o E. c E. p (y = pr z (pr o (pr c p)) /\ ((z = wb_else \/ z = wb_end) /\ (wb_byte o z p /\ c = mz) \/ E. a E. q E. d ((wb_instr o a q /\ pr z (pr q (pr d p)) e. i) /\ c = seq_cons a d) \/ E. q E. r E. s E. t E. a E. b E. d (((wb_byte o u4 q /\ wb_byte q u40 r) /\ (pr wb_else (pr r (pr a s)) e. i /\ (pr wb_end (pr s (pr b t)) e. i /\ pr z (pr t (pr d p)) e. i))) /\ c = seq_cons (w32_if (w32_sig mz mz) a b) d))))")
		(def F wb_expr ((O C P class)) wff #"wb_ind wb_codeRule (pr wb_end (pr O (pr C P)))")

		# The items of the sections
		(def F wb_import ((O X P class) (dummy m n j q r s set)) wff
			#"E. m E. n E. j E. q E. r E. s ((wb_name O m q /\ wb_name q n r) /\ (wb_byte r mz s /\ wb_u u20 s j P) /\ X = w32_import m n j)")
		(def F wb_table ((O N P class) (dummy q r set)) wff #"E. q E. r ((wb_byte O (wb_x wb_7 mz) q /\ wb_byte q mz r) /\ wb_u u40 r N P)")
		(def F wb_mem ((O N P class) (dummy q set)) wff #"E. q (wb_byte O mz q /\ wb_u u40 q N P)")
		(def F wb_export ((O X P class) (dummy n k j q r set)) wff
			#"E. n E. k E. j E. q E. r ((wb_name O n q /\ (wb_byte q k r /\ paLT k u4)) /\ (wb_u u20 r j P /\ X = w32_export n k j))")
		(def F wb_elem ((O X P class) (dummy a l q r o x p f set)) wff
			#"E. a E. l E. q E. r ((wb_u u20 O mz q /\ wb_expr q (bytes_one (w32_const u20 a)) r) /\ (wb_list o x p (E. f (wb_u u20 o f p /\ x = w32_some f)) r l P /\ X = w32_segment a l))")
		(def F wb_locals ((O X P class) (dummy n t q set)) wff #"E. n E. t E. q ((wb_u u20 O n q /\ wb_valtype q t P) /\ X = seq_rep t n)")
		(def F wb_func ((O X P class) (dummy l c q o x p set)) wff
			#"E. l E. c E. q ((wb_lists o x p (wb_locals o x p) O l q /\ wb_expr q c P) /\ X = pr l c)")
		(def F wb_code ((O X P class) (dummy o x p set)) wff #"wb_sized o x p (wb_func o x p) O X P")
		(def F wb_funcs ((T C class) (dummy i f t l c set)) class
			#"relationClass i f (E. t E. l E. c ((w32_hasAt T i t /\ w32_hasAt C i (pr l c)) /\ f = w32_defined t l c))")
		(def F wb_preamble () class
			#"seq_cons mz (seq_cons (wb_x wb_6 u1) (seq_cons (wb_x wb_7 wb_3) (seq_cons (wb_x wb_6 wb_d) (seq_cons u1 (seq_rep mz wb_3)))))")
		(def F wb_module ((O M class) (dummy y m t n l x e c a b d f g h j o v p i r s set)) wff
			#"E. y E. m E. t E. n E. l E. x E. e E. c E. a E. b E. d E. f E. g E. h E. j ((bytes_seq O (w32_len O) /\ seq_take O u8 = wb_preamble) /\ wb_section o v p u1 (wb_list i r s (wb_functype i r s) o v p) (seq_drop O u8) y a /\ wb_section o v p u2 (wb_list i r s (wb_import i r s) o v p) a m b /\ wb_section o v p wb_3 (wb_list i r s (wb_u u20 i r s) o v p) b t d /\ wb_section o v p u4 (wb_list i r s (wb_table i r s) o v p) d (bytes_one n) f /\ wb_section o v p wb_5 (wb_list i r s (wb_mem i r s) o v p) f (bytes_one l) g /\ wb_section o v p wb_7 (wb_list i r s (wb_export i r s) o v p) g x h /\ wb_section o v p wb_9 (wb_list i r s (wb_elem i r s) o v p) h e j /\ wb_section o v p wb_a (wb_list i r s (wb_code i r s) o v p) j c mz /\ w32_len t = w32_len c /\ M = w32_module y (w32_cat m (wb_funcs t c)) (w32_some n) (w32_limits l u10000) mz e mz x mz)")))
