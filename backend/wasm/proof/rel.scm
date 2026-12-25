# The simulation relation of the WASM backend, and what the main induction says
(define-library (backend wasm proof rel)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend wasm proof dec) F) backend/wasm/proof/dec:)
		(prefix (only (backend wasm proof export image) F) backend/wasm/proof/export/image:)
		(prefix (only (backend amd64-bootstrap proof sim halts) F) backend/amd64-bootstrap/proof/sim/halts:)
		(prefix (only (backend amd64-bootstrap proof sim narrow) F) backend/amd64-bootstrap/proof/sim/narrow:)
		(prefix (only (model yair bottom low) F) model/yair/bottom/low:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/rel"))
		(import-unit F backend/wasm/proof/dec:F)
		(import-unit F backend/wasm/proof/export/image:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/halts:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/narrow:F)
		(import-unit F model/yair/bottom/low:F)
		(define (st . lines) (fold (λ (s l) (string-append s " " l)) (car lines) (cdr lines)))

		(def F bwd_words ((P class) (dummy b w k set)) class #"relationClass b w (E. k pr b k e. sxd_prog P /\ w = pAdd wb_3 b)")
		(def F bwd_mem ((B M class) (dummy p i o set)) wff
			#"(bytes_seq B (w32_len B) /\ (~ paLT (w32_len B) u100000 /\ ~ paLT u100000000 (w32_len B))) /\ (E. p w32_memPages B p /\ A. i A. o (bytes_at M i o -> bytes_at B i o /\ ~ paLT i u100000))")
		(def F bwd_locals ((L G class) (dummy i v y t x set)) wff
			#"(seq_of L u1000 seq_univ /\ A. i A. v (bytes_at L i v -> E. x w32_valRel v u40 x)) /\ A. y A. t A. v (yb_at G y t v -> w32_hasAt L y (w32_val u40 v))")
		(def F bwd_widths ((E G class) (dummy y b t v n set)) wff
			#"A. y A. b (pr y b e. G -> (E. t E. v b = pr t v) /\ abp_narrow b) /\ A. y A. t A. v A. n (yb_at G y t v /\ (sx_isNat n /\ natv n = y) -> paLT mz (natv (ab_width E n)) -> t = yb_bv (natv (ab_width E n)))")
		(def F bwd_labels ((R class) (dummy j set)) wff #"E. j ((finiteNat j /\ ms j = w32_len R) /\ w32_hasAt R j (w32_funcLabel mz))")
		(def F bwd_table ((F class) (dummy i y set)) class
			#"relationClass i y (word_below (ms (natv (list_len F))) i /\ (i = mz /\ y = mz \/ ~ i = mz /\ y = w32_some (pAdd u2 i)))")
		(def F bwd_run ((F B C V L R class)) class #"w32_run (w32_store B (bwd_table F) mz) C V L R w32_afterRequest")
		(def F bwd_fits ((P J G class) (dummy e set)) wff
			#"sx_isBTerm J /\ E. e (sx_isList sxt_Bind e /\ (bw_fits J (list_len P) e = sx_True /\ bwd_widths e G))")
		(def F bwd_atBody ((P F A M G J class) (dummy b l r set)) wff
			#"E. b E. l E. r ((A = bwd_run F b (bwd_code (bw_body J)) mz l r /\ bwd_fits P J G) /\ ((bwd_mem b M /\ bwd_locals l G) /\ bwd_labels r))")

		(def F bwd_args ((V G A class) (dummy i z t x set)) wff
			#"((w32_typed V (seq_rep u40 (w32_len V)) /\ ~ V = mz) /\ A. i A. z (pr i z e. yb_args G A -> (E. t E. x z = pr t x) /\ abp_narrow z)) /\ (A. i (E. z pr i z e. A <-> ~ i = mz /\ word_below (w32_len V) i) /\ A. i A. t A. x (yb_at (yb_args G A) i t x -> w32_hasAt (w32_rev V) i (w32_val u40 x)))")
		(def F bwd_atJump ((F A B class) (dummy m g j a w k v u l r x c s t y set)) wff
			(st #"E. m E. g E. j E. a E. w E. k E. v E. u E. l E. r E. x ("
				#"((B = yb_state m g j /\ A = bwd_run F k (seq_cons x mz) v l r) /\ ((bwd_mem k m /\ bwd_labels r) /\ bwd_args u g a)) /\ ("
				#"j = yb_jump w a /\ (x = w32_returnCall (pAdd wb_5 w) /\ v = u) \/"
				#"E. c E. s (j = yb_jumpInd c a /\ (yb_at g c (yb_code s) w /\ A. t A. y (yb_at g c t y -> y = w))) /\"
				#"(x = w32_returnCallIndirect (pAdd u2 (w32_len u)) /\ E. c (paRem w u100000000 c /\ v = seq_cons (w32_val u20 c) u))))"))
		(def F bwd_atExit ((F A B class) (dummy m g c w k i r l n set)) wff
			(st #"E. m E. g E. c E. w E. k ("
				#"(B = yb_state m g (linux_amd64_exit c) /\ yb_at g c (yb_bv u40) w) /\ ("
				#"bytes_seq k (w32_len k) /\ paLT w (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) /\ E. i E. r A = w32_pending (w32_importId u2 wp1_module wp1_exit) wp1_exitSig"
				#"(bytes_one (w32_val u20 w)) mz (w32_store k (bwd_table F) mz) r \/"
				#"E. l E. r E. n (bwd_labels r /\ A = bwd_run F k (seq_cons (w32_returnCall u4) mz) mz l r)))"))
		(def F bwd_atLet ((P B M G O X J K L R class)) wff
			#"(B = yb_state M G (sxd_term (sx_bLet X O J)) /\ bwd_fits P (sx_bLet X O J) G) /\ ((bwd_mem K M /\ bwd_locals L G) /\ bwd_labels R)")
		(def F bwd_atCall ((P F A B class) (dummy m g o x j k l r f a n u p c q d h i z set)) wff
			(st #"E. m E. g E. o E. x E. j E. k E. l E. r E. f E. a E. n E. u E. p E. c E. q E. d E. h E. i E. z ("
				#"(bwd_atLet P B m g o x j k l r /\"
				#"((sxd_op o = wasip1_read f a n /\ (d = mz /\ q = wp1_read) \/ sxd_op o = wasip1_write f a n /\ (d = u1 /\ q = wp1_write)) /\"
				#"((yb_at g f (yb_bv u40) u /\ yb_at g a (yb_bv u40) p) /\ yb_at g n (yb_bv u40) c))) /\"
				#"(((paRem p u100000000 h /\ wp1_word k mz h) /\ (paRem c u100000000 i /\ wp1_word k u4 i)) /\"
				#"(paRem u u100000000 z /\ A = w32_pending (w32_importId d wp1_module q) wp1_ioSig"
				#"(seq_cons (w32_val u20 z) (seq_cons (w32_val u20 mz) (seq_cons (w32_val u20 u1) (bytes_one (w32_val u20 u8))))) mz"
				#"(w32_store k (bwd_table F) mz) (w32_toCaller (bwd_code (bw_count x (bw_body j))) mz l r w32_afterRequest))))"))
		(def F bwd_atGrow ((P F A B class) (dummy m g o x j k l r n c q set)) wff
			(st #"E. m E. g E. o E. x E. j E. k E. l E. r E. n E. c E. q (bwd_atLet P B m g o x j k l r /\"
				#"((sxd_op o = linux_amd64_mmap n /\ (yb_at g n (yb_bv u40) c /\ paLT c u100000000)) /\"
				#"((yb_bits u20 q /\ ~ paLT (pMul q u10000) c) /\"
				#"A = bwd_run F k (seq_cons w32_memoryGrow (bwd_line (sx_Cons sx_wExtend (sx_Cons (sx_wSet x) sx_Nil)))) (bytes_one (w32_val u20 q)) l"
				#"(seq_cons (w32_label (w32_sig mz mz) mz (bwd_code (bw_address x (bw_body j))) mz) r))))"))
		(def F bwd_rel ((P F class) (dummy a b set)) class
			#"relationClass a b (a = mz \/ (bwd_atJump F a b \/ bwd_atExit F a b) \/ (bwd_atCall P F a b \/ bwd_atGrow P F a b))")

		(def F bwd_steps ((M F class)) class #"w32_steps (bwd_module M F) wp1_host")
		(def F bwd_bottom ((P class)) class #"yb_step (sxd_prog P) (bwd_words P)")
		(def F bwd_bodyOk ((M P F J class) (dummy a b m g set)) wff
			#"A. a A. b A. m A. g (b = yb_state m g (sxd_term J) /\ bwd_atBody P F a m g J -> abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) a b)")
		(def F bwd_ofImage ((M P F class) (dummy o set)) wff
			#"(sx_isList sxt_BBlock P /\ (M = nat_inc (bw_most P) /\ F = bw_compile P)) /\ E. o bw_image P = sx_Some o")))
