# What the stack of a compiled program has, and what each body that the compiler makes does with it
(define-library (frontend sx baseline proof routines)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (frontend sx baseline proof inout) F) frontend/sx/baseline/proof/inout:)
		(prefix (only (frontend sx baseline export stack) F) frontend/sx/baseline/export/stack:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/routines"))
		(import-unit F frontend/sx/baseline/proof/inout:F)
		(import-unit F frontend/sx/baseline/export/stack:F)

		(def F skd_val ((V class)) class #"pr u1 V")
		(def F skd_ret ((N class)) class #"pr mz N")
		(def F skd_slot ((H X E class) (dummy v o n set)) wff
			#"E. v E. o (E = skd_val v /\ (X = yo_ofObj o /\ skt_is H o v)) \/ E. n (E = skd_ret n /\ X = yo_ofCode skl_ends n)")
		(def F skd_slotsRule ((H S class) (dummy i y p x e z set)) class
			#"relationClass i y (y = pr mz mz \/ E. p E. x E. e E. z (((skv_is S p x /\ skd_slot H x e) /\ pr p z e. i) /\ y = pr (ms p) (pr e z)))")
		(def F skd_stack ((H O W Z class) (dummy s set)) wff
			#"~ paLT u10000000 W /\ E. s (skv_obj H O u10000000 mz s (seq_rep mz mz) /\ sx_ind (skd_slotsRule H s) (pr W Z))")
		(def F skd_dropRule ((dummy i y n e z r set)) class
			#"relationClass i y (E. z y = pr mz (pr z z) \/ E. n E. e E. z E. r (pr n (pr z r) e. i /\ y = pr (ms n) (pr (pr e z) r)))")
		(def F skd_drop ((N Z R class)) wff #"sx_ind skd_dropRule (pr N (pr Z R))")
		(def F skd_pushRule ((dummy i y k l v w z set)) class
			#"relationClass i y (E. z y = pr mz (pr mz (pr z z)) \/ E. k E. l E. v E. w E. z (pr k (pr l (pr (pr (skd_val v) z) w)) e. i /\ y = pr (ms k) (pr (pr v l) (pr z w))))")
		(def F skd_push ((K L Z Y class)) wff #"sx_ind skd_pushRule (pr K (pr L (pr Z Y)))")
		(def F skd_len ((K L class) (dummy y set)) wff #"E. y skd_push K L mz y")
		(def F skd_numRule ((dummy i y v r x set)) class
			#"relationClass i y (E. v y = pr v (pr u1 v) \/ E. v E. r E. x (pr v (pr r (sxm_B0 x)) e. i /\ y = pr v (pr (Tb0 r) x) \/ pr v (pr r (sxm_B1 x)) e. i /\ y = pr v (pr (Tb1 r) x)))")
		(def F skd_num ((V R X class)) wff #"sx_ind skd_numRule (pr V (pr R X))")
		(def F skd_env ((O W class)) class #"sxd_from1 (sxd_cons (pr yo_any (yo_ofObj O)) (sxd_cons (pr (yb_bv u40) W) mz))")
		(def F skd_goes ((I T P R B N Z class) (dummy k h m o w set)) wff
			#"E. k (skv_is P N (pr skl_ends k) /\ A. h A. m A. o A. w (skd_stack h o w Z -> skr_safe I T (yo_step P) R (yo_state h m (skd_env o w) k) B))")
		(def F skd_does ((I T P R B U Z class) (dummy h m o w set)) wff
			#"A. h A. m A. o A. w (skd_stack h o w Z -> skr_next I T (yo_step P) R (yo_state h m (skd_env o w) (yod_term U)) B)")

		(define F (congr-lemmas F '((skd_val 1 #f) (skd_ret 1 #f) (skd_drop 3 #t) (skd_push 4 #t) (skd_len 2 #t))))

		# -- The rules, by the number of the routine

		(def F skd_ruleFrame ((I T P R B class) (dummy l z k set)) wff
			#"A. l A. z ((sx_isNat l /\ E. k skv_is P (ms (natv l)) (pr skl_ends k)) /\ skd_goes I T P R B (natv l) (pr (skd_ret (ms (natv l))) z) -> skd_does I T P R B (sx_oLet (sx_B1 (sx_B1 sx_Z)) (sx_oAddr (nat_inc l)) (sx_oLet (sx_B1 (sx_B1 sx_Z)) (sx_oToAny (sx_B1 (sx_B1 sx_Z))) (sx_oLet (sx_B0 (sx_B0 (sx_B1 sx_Z))) (sx_oAddr l) (sx_oJump (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))) (sx_Cons (sx_B1 sx_Z) (sx_Cons (sx_B0 (sx_B1 sx_Z)) (sx_Cons (sx_B1 (sx_B1 sx_Z)) (sx_Cons (sx_B0 (sx_B0 (sx_B1 sx_Z))) sx_Nil)))))))) z)")
		# 17
		(def F skd_ruleVar ((I T P R B class) (dummy i l d e y z set)) wff
			#"A. i A. l A. d A. e A. y A. z (((sx_isNat i /\ sx_isNat l) /\ (natv i = ms d /\ skd_drop d z (pr e y))) /\ skd_goes I T P R B (natv l) (pr e z) -> skd_does I T P R B (sk_to (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))) (sx_Cons i sx_Nil) (sx_Cons l sx_Nil)) z)")
		# 18
		(def F skd_ruleCon ((I T P R B class) (dummy i l t k a y z set)) wff
			#"A. i A. l A. t A. k A. a A. y A. z ((((sx_isNat i /\ sx_isNat l) /\ natv i = pAdd (pMul u100 t) k) /\ (((pNat t /\ paLT t u10000) /\ (pNat k /\ paLT k u100)) /\ skd_push k a y z)) /\ skd_goes I T P R B (natv l) (pr (skd_val (pr t a)) y) -> skd_does I T P R B (sk_to (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B1 sx_Z))))) (sx_Cons i sx_Nil) (sx_Cons l sx_Nil)) z)")
		# 21
		(def F skd_ruleNum ((I T P R B class) (dummy i l v z set)) wff
			#"A. i A. l A. v A. z ((((sx_isNat i /\ sx_isNat l) /\ paLT (natv i) word_mod64) /\ skd_num v (natv i) sxm_Z) /\ skd_goes I T P R B (natv l) (pr (skd_val v) z) -> skd_does I T P R B (sk_to (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B1 sx_Z))))) (sx_Cons i sx_Nil) (sx_Cons l sx_Nil)) z)")
		# 24
		(def F skd_ruleField ((I T P R B class) (dummy m i l d t a b u y z set)) wff
			#"A. m A. i A. l A. d A. t A. a A. b A. u A. y A. z (((((sx_isNat m /\ sx_isNat i) /\ sx_isNat l) /\ natv m = ms d) /\ (skd_drop d z (pr (skd_val (pr t a)) y) /\ skd_drop (natv i) a (pr u b))) /\ skd_goes I T P R B (natv l) (pr (skd_val u) z) -> skd_does I T P R B (sk_to (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) (sx_Cons m (sx_Cons i sx_Nil)) (sx_Cons l sx_Nil)) z)")
		# 25
		(def F skd_ruleTest ((I T P R B class) (dummy i d l j t k v y x z a b set)) wff
			#"A. i A. d A. l A. j A. t A. k A. v A. y A. x A. z ((((((sx_isNat i /\ sx_isNat d) /\ (sx_isNat l /\ sx_isNat j)) /\ (natv i = pAdd (pMul u100 t) k /\ ((pNat t /\ paLT t u10000) /\ (pNat k /\ paLT k u100)))) /\ ((E. b skv_is P (natv l) (pr skl_ends b) /\ E. b skv_is P (natv j) (pr skl_ends b)) /\ (z = pr (skd_val v) y /\ skd_drop (natv d) z x))) /\ ((E. a (v = pr t a /\ skd_len k a) -> skd_goes I T P R B (natv l) z) /\ (~ E. a (v = pr t a /\ skd_len k a) -> skd_goes I T P R B (natv j) x))) -> skd_does I T P R B (sk_to (sx_B1 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) (sx_Cons i (sx_Cons d sx_Nil)) (sx_Cons l (sx_Cons j sx_Nil))) z)")
		# 26
		(def F skd_ruleRet ((I T P R B class) (dummy i d n v y x z set)) wff
			#"A. i A. d A. n A. v A. y A. x A. z (((sx_isNat i /\ natv i = ms d) /\ (z = pr (skd_val v) y /\ skd_drop d z (pr (skd_ret n) x))) /\ skd_goes I T P R B n (pr (skd_val v) x) -> skd_does I T P R B (sk_to (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) (sx_Cons i sx_Nil) sx_Nil) z)")
		# 27
		(def F skd_ruleTail ((I T P R B class) (dummy a d g q x y w z set)) wff
			#"A. a A. d A. g A. q A. x A. y A. w A. z (((((sx_isNat a /\ sx_isNat d) /\ sx_isNat g) /\ ~ paLT (natv d) (natv a)) /\ ((skd_push (natv a) q x z /\ skd_drop (natv d) z y) /\ skd_push (natv a) q y w)) /\ skd_goes I T P R B (natv g) w -> skd_does I T P R B (sk_to (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) (sx_Cons a (sx_Cons d sx_Nil)) (sx_Cons g sx_Nil)) z)")
		(def F skd_ruleCall ((I T P R B class) (dummy g z set)) wff
			#"A. g A. z (sx_isNat g /\ skd_goes I T P R B (natv g) z -> skd_does I T P R B (sx_oJump g (sx_Cons (sx_B1 sx_Z) (sx_Cons (sx_B0 (sx_B1 sx_Z)) sx_Nil))) z)")
		(def F skd_ruleNone ((I T P R B class) (dummy z set)) wff
			#"A. z (skd_does I T P R B (sx_oJump (sx_B1 sx_Z) sx_Nil) z /\ skd_goes I T P R B (Tb1 (Tb1 (Tb1 u1))) z)")
		(def F skd_rules ((I T P R B class)) wff
			#"((skd_ruleFrame I T P R B /\ skd_ruleVar I T P R B) /\ (skd_ruleCon I T P R B /\ skd_ruleNum I T P R B)) /\ (((skd_ruleField I T P R B /\ skd_ruleTest I T P R B) /\ (skd_ruleRet I T P R B /\ skd_ruleTail I T P R B)) /\ (skd_ruleCall I T P R B /\ skd_ruleNone I T P R B))")))
