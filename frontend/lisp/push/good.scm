# Which bodies of the dialect do what an expression of the machine says
(define-library (frontend lisp push good)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp push relate) F) frontend/lisp/push/relate:))
	(export F rule)
	(begin
		(define F (unit "frontend/lisp/push/good"))
		(import-unit F frontend/lisp/push/relate:F)
		(def F lpg_takes ((Q N T class) (dummy a c g h set)) wff
			(str #"A. a A. g (E. h lm_binds Q a g h -> E. c ll_takes a N c) /\ "
				#"A. a A. c A. g (ll_takes a N c -> E. h (lm_binds Q a g h /\ lm_binds T c g h))"))
		(def F lpg_var ((M S X I J class) (dummy g h v w set)) wff
			#"A. g A. h (lpr_env M S g h -> E. v ll_look g I J v /\ A. v (ll_look g I J v -> E. w (lpr_value M v w /\ pr X w e. h)))")
		(def F lpg_op ((M S E G F class) (dummy v w x i j q e n b set)) wff
			(flat #"E. v E. w (E = lm_const w /\ (F = ll_const v /\ lpr_value M v w)) \/
				E. x E. i E. j (E = lm_var x /\ (F = ll_var G i j /\ lpg_var M S x i j)) \/
				E. q E. e E. n E. b (E = lm_lam q e /\ (F = ll_closure n b G /\ lpr_only M b (lpr_lambda n q e S)))"))
		(def F lpg_group ((M S R T class) (dummy i n b q e set)) wff
			#"A. i A. n A. b (pr i (pr n b) e. R -> E. q E. e lpr_only M b (lpr_lambda n q e (lpr_group R T S)))")
		(def F lpg_orderRule ((dummy i y l x n r set)) class
			#"relationClass i y (E. n y = pr mz (pr n n) \/ E. l E. x E. n E. r (pr l (pr (pr x n) r) e. i /\ y = pr (pr l x) (pr n r)))")
		(def F lpg_order ((L N R class)) wff #"sx_ind lpg_orderRule (pr L (pr N R))")
		(def F lpg_savesRule ((G K class) (dummy i y l x a n r set)) class
			(flat #"relationClass i y (y = pr mz (pr (yb_set (yb_set mz u1 G) u2 K) (pr (Tb1 u1) mz)) \/
				E. l E. x E. a E. n E. r (pr l (pr a (pr n r)) e. i /\ y = pr (pr l x) (pr (yb_set a n x) (pr (ms n) (pr r n)))))"))
		(def F lpg_saves ((G K L A N R class)) wff #"sx_ind (lpg_savesRule G K) (pr L (pr A (pr N R)))")
		(def F lpg_block ((P B T J class)) wff #"pNat B /\ pr B (pr T J) e. P")
		(def F lpg_rest ((N class) (dummy i t set)) class
			(flat #"relationClass i t (((i = mz /\ t = ll_value) \/ (i = u1 /\ t = ll_env)) \/
				((i = u2 /\ t = ll_cont) \/ ((pNat i /\ (paLT u2 i /\ paLT i N)) /\ t = ll_value)))"))
		(def F lpg_isE ((E S G K F J class)) class #"pr mz (pr (pr (pr E S) (pr G K)) (pr F J))")
		(def F lpg_isA ((E S G K F L J class)) class #"pr u1 (pr (pr (pr E S) (pr G K)) (pr (pr F L) J))")
		(def F lpg_choose ((X F J K class)) class #"yb_let F (ll_isFalse X) (yb_branch F K J)")
		(define rule
			(flat #"E. e E. s E. g E. k E. f E. o (lpg_op M s e g o /\ y = lpg_isE e s g k f (yb_let f o (ll_return k f))) \/
				E. e E. s E. g E. k E. f E. j (lpg_isA e s g k f mz j e. i /\ y = lpg_isE (lm_call e) s g k f j) \/
				E. a E. b E. c E. s E. g E. k E. f E. o E. j E. h ((lpg_op M s a g o /\ (lpg_isE b s g k (ms (ms f)) j e. i /\ lpg_isE c s g k (ms (ms f)) h e. i)) /\
					y = lpg_isE (lm_if a b c) s g k f (yb_let f o (lpg_choose f (ms f) j h))) \/
				E. a E. b E. c E. s E. g E. k E. f E. n E. j E. h E. m ((lpg_isE a s g f (ms f) m e. i /\
						(lpg_block P n (lpg_rest (Tb1 u1)) (lpg_choose mz (Tb1 u1) j h) /\ (lpg_isE b s u1 u2 u4 j e. i /\ lpg_isE c s u1 u2 u4 h e. i))) /\
					y = lpg_isE (lm_if a b c) s g k f (yb_let f (ll_frame n (yb_set (yb_set mz u1 g) u2 k)) m)) \/
				E. a E. b E. s E. g E. k E. f E. o E. j ((lpg_op M s a g o /\ lpg_isE b s g k (ms f) j e. i) /\
					y = lpg_isE (lm_seq a b) s g k f (yb_let f o j)) \/
				E. a E. b E. s E. g E. k E. f E. n E. j E. m ((lpg_isE a s g f (ms f) m e. i /\
						(lpg_block P n (lpg_rest (Tb1 u1)) j /\ lpg_isE b s u1 u2 (Tb1 u1) j e. i)) /\
					y = lpg_isE (lm_seq a b) s g k f (yb_let f (ll_frame n (yb_set (yb_set mz u1 g) u2 k)) m)) \/
				E. x E. a E. b E. s E. g E. k E. f E. o E. j ((lpg_op M s a g o /\ lpg_isE b (lpr_args (lm_qArg x lm_qEnd) s) (ms f) k (ms (ms f)) j e. i) /\
					y = lpg_isE (lt_let x a b) s g k f (yb_let f o (yb_let (ms f) (ll_bind g f) j))) \/
				E. x E. a E. b E. s E. g E. k E. f E. n E. j E. m ((lpg_isE a s g f (ms f) m e. i /\
						(lpg_block P n (lpg_rest (Tb1 u1)) (yb_let (Tb1 u1) (ll_bind u1 mz) j) /\ lpg_isE b (lpr_args (lm_qArg x lm_qEnd) s) (Tb1 u1) u2 u4 j e. i)) /\
					y = lpg_isE (lt_let x a b) s g k f (yb_let f (ll_frame n (yb_set (yb_set mz u1 g) u2 k)) m)) \/
				E. e E. s E. g E. k E. f E. n E. j ((lpg_block P n (lpg_rest (Tb1 u1)) j /\ lpg_isE e s u1 u2 (Tb1 u1) j e. i) /\
					y = lpg_isE e s g k f (yb_let f (ll_frame n (yb_set (yb_set mz u1 g) u2 k)) (yb_let (ms f) (ll_const lm_nil) (ll_return f (ms f))))) \/
				E. e E. s E. g E. k E. f E. r E. t E. j ((lpg_group M s r t /\ lpg_isE e (lpr_group r t s) f k (ms f) j e. i) /\
					y = lpg_isE (lm_rec t e) s g k f (yb_let f (ll_rec r g) j)) \/
				E. s E. g E. k E. f E. l E. h E. r (lpg_order l mz (pr h r) /\ y = lpg_isA lm_end s g k f l (ll_apply h r k)) \/
				E. e E. a E. s E. g E. k E. f E. l E. o E. j ((lpg_op M s e g o /\ lpg_isA a s g k (ms f) (pr l f) j e. i) /\
					y = lpg_isA (lm_arg e a) s g k f l (yb_let f o j)) \/
				E. e E. a E. s E. g E. k E. f E. l E. j E. m E. n E. p E. q E. r ((lpg_isE e s g f (ms f) m e. i /\ (lpg_saves g k l p q r /\
						(lpg_block P n (lpg_rest q) j /\ lpg_isA a s u1 u2 q (pr r mz) j e. i))) /\
					y = lpg_isA (lm_arg e a) s g k f l (yb_let f (ll_frame n p) m))"))
		(def F lpg_rule ((P M class) (dummy i x y a b c e f g h j k l m n o p q r s t set)) class (string-append "relationClass i y (" rule ")"))
		(def F lpg_expr ((P M E S G K F J class)) wff #"sx_ind (lpg_rule P M) (lpg_isE E S G K F J)")
		(def F lpg_spine ((P M E S G K F L J class)) wff #"sx_ind (lpg_rule P M) (lpg_isA E S G K F L J)")
		(def F lpg_only ((P class) (dummy b x y set)) wff #"A. b A. x A. y (pr b x e. P /\ pr b y e. P -> x = y)")
		(def F lpg_lambdas ((P M class) (dummy b u n q e s t j set)) wff
			(flat #"A. b A. u (pr b u e. M -> lpr_only M b u /\ E. n E. q E. e E. s E. t E. j ((u = lpr_lambda n q e s /\ lpg_takes q n t) /\
				(lpg_block P b lpd_body j /\ lpg_expr P M e (lpr_args t s) mz u1 u2 j)))"))
		(def F lpg_program ((P E class) (dummy m j set)) wff
			#"lpg_only P /\ E. m (lpg_lambdas P m /\ E. j (lpg_block P mz lpd_body j /\ lpg_expr P m E mz mz u1 u2 j))")))
