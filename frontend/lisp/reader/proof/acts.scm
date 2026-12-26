# The definitions of acts.mm0
(define-library (frontend lisp reader proof acts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp push orders) F) frontend/lisp/push/orders:)
		(prefix (only (frontend lisp push params) F) frontend/lisp/push/params:)
		(prefix (only (frontend lisp push lambdas) F) frontend/lisp/push/lambdas:))
	(export F plug-rule which-rule at-rule lams-rule ends-rule count-rule)
	(begin
		(define (rule body) (str "relationClass i y (" body ")"))
		(define F (unit "frontend/lisp/reader/proof/acts"))
		(import-unit F frontend/lisp/push/orders:F)
		(import-unit F frontend/lisp/push/params:F)
		(import-unit F frontend/lisp/push/lambdas:F)
		(def F lra_st ((I O N S Z B class)) class #"pr (pr I O) (pr (pr N S) (pr Z B))")
		(def F lra_ex ((D class)) class #"pr mz D")
		(def F lra_fm ((D class)) class #"pr u1 D")
		(def F lra_do ((T G K F class)) class #"pr mz (pr T (pr G (pr K F)))")
		(def F lra_args ((L G K F W class)) class #"pr u1 (pr L (pr G (pr K (pr F W))))")
		(def F lra_arms ((C E G K F X class)) class #"pr u2 (pr (pr C E) (pr G (pr K (pr F X))))")
		(def F lra_name ((X T G K F V class)) class #"pr (Tb1 u1) (pr (pr X T) (pr G (pr K (pr F V))))")
		(def F lra_rest ((N T X class)) class #"pr u4 (pr N (pr T X))")
		(def F lra_body ((N C Q R T D class)) class #"pr (Tb1 u2) (pr N (pr (pr C Q) (pr (pr R T) D)))")
		(def F lra_leave ((N S class)) class #"pr (Tb0 (Tb1 u1)) (pr N S)")
		(def F lra_end ((B T O class)) class #"pr (Tb1 (Tb1 u1)) (pr B (pr T O))")
		(def F lra_let ((F X O class)) class #"pr u1 (pr (pr F X) O)")
		(def F lra_one ((X O class)) class #"pr u2 (pr X O)")
		(def F lra_two ((X K O class)) class #"pr (Tb1 u1) (pr X (pr K O))")
		(def F lra_got ((J class)) class #"pr u4 J")
		(define plug-rule
			(flat #"
			E. j y = pr mz (pr j (lra_got j)) \/
			E. o E. f E. x E. j E. p (pr o (pr (yb_let f x j) p) e. i /\ y = pr (lra_let f x o) (pr j p)) \/
			E. o E. x E. j y = pr (lra_one x o) (pr j (lra_two x j o)) \/
			E. o E. x E. k E. j E. p (pr o (pr (yb_branch x k j) p) e. i /\ y = pr (lra_two x k o) (pr j p))"))
		(def F lra_plugRule ((dummy i y o f x k j p set)) class
			(rule plug-rule))
		(def F lra_plug ((O J P class)) wff #"sx_ind lra_plugRule (pr O (pr J P))")
		(def F lra_group ((R D N V S class)) class #"pr (pr u2 (pr (pr R D) (pr N V))) S")
		(def F lra_gives ((Q X J class) (dummy a g h v z set)) wff
			(flat #"A. a A. g A. h (lm_binds Q a g h ->
			E. v E. z ll_drop a J (lm_pair v z) /\ A. v (E. z ll_drop a J (lm_pair v z) -> pr X v e. h))"))
		(def F lra_keeps ((Q X class) (dummy a g h w set)) wff #"A. a A. g A. h (lm_binds Q a g h -> A. w (pr X w e. g -> pr X w e. h))")
		(define which-rule
			(flat #"
			E. x E. a E. d y = pr (lm_pair (lp_two x a) d) (pr x mz) \/
			E. d E. x E. z E. a E. j ((pr d (pr x j) e. i /\ (pNat j /\ ~ z = x)) /\ y = pr (lm_pair (lp_two z a) d) (pr x (ms j)))"))
		(def F lra_whichRule ((dummy i y d x a z c j set)) class
			(rule which-rule))
		(def F lra_which ((D X J class)) wff #"sx_ind lra_whichRule (pr D (pr X J))")
		(define at-rule
			(flat #"
			E. q E. s E. x E. j (lra_gives q x j /\ y = pr (pr (lpr_args q s) x) (pr mz j)) \/
			E. q E. s E. x E. j E. k ((pr (pr s x) (pr k j) e. i /\ (lra_keeps q x /\ pNat k)) /\ y = pr (pr (lpr_args q s) x) (pr (ms k) j)) \/
			E. r E. d E. n E. v E. s E. x E. j (lra_which d x j /\ y = pr (pr (lra_group r d n v s) x) (pr mz j)) \/
			E. r E. d E. n E. v E. s E. x E. j E. k ((pr (pr s x) (pr k j) e. i /\ (~ x e. v /\ pNat k)) /\ y = pr (pr (lra_group r d n v s) x) (pr (ms k) j))"))
		(def F lra_atRule ((dummy i y q s x j k r d n v set)) class
			(rule at-rule))
		(def F lra_at ((S X I J class)) wff #"sx_ind lra_atRule (pr (pr S X) (pr I J))")
		(def F lra_lam ((A C Q R T D class) (dummy p set)) wff #"E. p (A = lt_l3 lt_lambda p D /\ (lt_params p Q T /\ lpg_takes Q C R))")
		(def F lra_data ((V class) (dummy m set)) wff #"A. m lpr_value m V V")
		(def F lra_few ((X class)) wff #"pNat X /\ ~ paLT (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))))) X")
		(def F lra_many ((X class)) wff #"pNat X /\ paLT X u8000000")
		(def F lra_below ((R class) (dummy i m w set)) wff #"E. m (lra_many m /\ A. i A. w (pr i w e. R -> paLT i m))")
		(def F lra_takes ((C class) (dummy n r set)) wff #"E. r E. n (C = ll_count r n /\ ((r = mz \/ r = u1) /\ lra_many n))")
		(define count-rule #"y = pr mz mz \/ E. w E. x E. k (pr w k e. i /\ y = pr (pr w x) (ms k))")
		(def F lra_countRule ((dummy i y w x k set)) class
			(rule count-rule))
		(def F lra_counts ((W K class)) wff #"sx_ind lra_countRule (pr W K)")
		(def F lra_op ((N S D G F I J class) (dummy i j v n c q r t e set)) wff
			(flat #"E. i E. j (((lt_free D /\ D e. N) /\ (lra_few i /\ lra_many j)) /\ (lra_at S D i j /\ (F = ll_var G i j /\ J = I))) \/
			E. v (((lt_free D /\ ~ D e. N) /\ pr D v e. lt_globals) /\ (lra_data v /\ (F = ll_const v /\ J = I))) \/
			E. v (D = lp_two lt_quote v /\ (lra_data v /\ (F = ll_const v /\ J = I))) \/
			E. n E. c E. q E. r E. t E. e (lra_lam D c q r t e /\ (F = ll_closure c n G /\ J = pr (lra_body n c q r t e) I))"))
		(def F lra_with ((N T A G K F V X class) (dummy b c d e x set)) wff
			(flat #"E. b E. c (T = lra_ex (lt_l4 lt_if A b c) /\ X = lra_arms b c G K F V) \/
			E. b (T = lra_ex (lt_l3 lt_seq A b) /\ X = lra_do (lra_ex b) G K F) \/
			E. x E. b ((T = lra_ex (lt_l4 lt_letWord x A b) /\ lt_free x) /\ X = lra_name x (lra_ex b) G K F V) \/
			E. e E. x E. d ((T = lra_fm (lm_pair e d) /\ (lt_defines e x A /\ ~ lt_isLambda A)) /\ ((lt_free x /\ ~ x ec. lt_taken N) /\ X = lra_name x (lra_fm d) G K F V))"))
		(def F lra_groups ((N T P V U class) (dummy b d g x set)) wff
			(flat #"E. b (T = lra_ex (lt_l3 lt_letrec P b) /\ U = lra_ex b) \/
			E. d E. g ((T = lra_fm d /\ U = lra_fm g) /\ ((lt_group d P g /\ ~ P = lm_nil) /\ ~ E. x (x ec. lt_taken N /\ x ec. V)))"))
		(define lams-rule
			(flat #"
			E. j E. p (pNat j /\ y = pr (pr lm_nil j) (pr (pr mz mz) (pr p p))) \/
			E. d E. j E. r E. v E. p E. o E. x E. a E. n E. c E. q E. s E. t E. e (((pNat j /\ (lt_free x /\ ~ x e. v)) /\ lra_lam a c q s t e) /\
			(pr (pr d (ms j)) (pr (pr r v) (pr (pr (lra_body n c q s t e) p) o)) e. i /\
			y = pr (pr (lm_pair (lp_two x a) d) j) (pr (pr (yb_set r j (pr c n)) (lt_add v x)) (pr p o))))"))
		(def F lra_lamsRule ((dummy i y d j r v p q x a n c e t s o set)) class
			(rule lams-rule))
		(def F lra_lams ((D J R V I P class)) wff #"sx_ind lra_lamsRule (pr (pr D J) (pr (pr R V) (pr I P)))")
		(def F lra_two2 ((G K class)) class #"yb_set (yb_set mz u1 G) u2 K")
		(def F lra_frame ((O F N P class)) class #"lra_let F (ll_frame N P) O")
		(def F lra_doing ((T G K F I O N S Z B Y class) (dummy n p x j a w c r v u i set)) wff
			(flat #"E. a E. x E. j E. p ((T = lra_ex a /\ lra_op N S a G x I j) /\ (lra_plug O (yb_let F x (ll_return K F)) p /\ Y = lra_st j p N S Z B)) \/
			E. i E. j E. p (((T = lra_fm lm_nil /\ (lra_few i /\ lra_many j)) /\ (lt_main e. N /\ lra_at S lt_main i j)) /\
			(lra_plug O (yb_let F (ll_var G i j) (ll_return K F)) p /\ Y = lra_st I p N S Z B)) \/
			E. a E. c (T = lra_ex (lm_pair a c) /\ Y = lra_st (pr (lra_args (lm_pair a c) G K F mz) I) O N S Z B) \/
			E. a E. w E. x E. j (lra_with N T a G K (ms F) F w /\ (lra_op N S a G x I j /\ Y = lra_st (pr w j) (lra_let F x O) N S Z B)) \/
			E. a E. w E. n (lra_with N T a u1 u2 (Tb1 u1) mz w /\
			Y = lra_st (pr (lra_do (lra_ex a) G F (ms F)) (pr (lra_rest n (lpg_rest (Tb1 u1)) w) I)) (lra_frame O F n (lra_two2 G K)) N S Z B) \/
			E. a E. r E. v E. u E. j (((lra_groups N T a v u /\ lra_below r) /\ lra_lams a mz r v (pr (lra_do u F K (ms F)) (pr (lra_leave N S) I)) j) /\
			Y = lra_st j (lra_let F (ll_rec r G) O) (lt_both N v) (lra_group r a N v S) Z B)"))
		(def F lra_cutting ((T G K F I O N S Z B Y class) (dummy n p set)) wff
			(flat #"E. n E. p (lra_plug O (yb_let F (ll_frame n (lra_two2 G K)) (yb_let (ms F) (ll_const lm_nil) (ll_return F (ms F)))) p /\
			Y = lra_st (pr (lra_rest n (lpg_rest (Tb1 u1)) (lra_do T u1 u2 (Tb1 u1))) I) p N S Z B)"))
		(def F lra_rowCut ((X I O N S Z B Y class) (dummy t g k f set)) wff
			#"E. t E. g E. k E. f (X = lra_do t g k f /\ lra_cutting t g k f I O N S Z B Y)")
		(def F lra_rowDo ((X I O N S Z B Y class) (dummy t g k f set)) wff
			#"E. t E. g E. k E. f (X = lra_do t g k f /\ (lra_doing t g k f I O N S Z B Y /\ ~ paLT u40 f))")
		(def F lra_values ((W class) (dummy k set)) wff #"E. k (lra_counts W k /\ lra_few k)")
		(def F lra_passes ((W class) (dummy k set)) wff #"E. k (lra_counts W (ms k) /\ lra_few k)")
		(def F lra_calling ((L G K F W I O N S Z B Y class) (dummy h r p a d x j n q set)) wff
			(flat #"E. h E. r E. p (((L = lm_nil /\ lra_passes W) /\ lpg_order W mz (pr h r)) /\ (lra_plug O (ll_apply h r K) p /\ Y = lra_st I p N S Z B)) \/
			E. a E. d E. x E. j (((L = lm_pair a d /\ lra_values W) /\ lra_op N S a G x I j) /\
			Y = lra_st (pr (lra_args d G K (ms F) (pr W F)) j) (lra_let F x O) N S Z B) \/
			E. a E. d E. n E. p E. q E. r (((L = lm_pair a d /\ lra_few q) /\ lpg_saves G K W p q r) /\
			Y = lra_st (pr (lra_do (lra_ex a) G F (ms F)) (pr (lra_rest n (lpg_rest q) (lra_args d u1 u2 q (pr r mz))) I)) (lra_frame O F n p) N S Z B)"))
		(def F lra_rowArgs ((X I O N S Z B Y class) (dummy l g k f w set)) wff
			#"E. l E. g E. k E. f E. w (X = lra_args l g k f w /\ lra_calling l g k f w I O N S Z B Y)")
		(def F lra_rowValue ((X I O N S Z B Y class) (dummy c e g k f x t v set)) wff
			(flat #"E. c E. e E. g E. k E. f E. x (X = lra_arms c e g k f x /\
			Y = lra_st (pr (lra_do (lra_ex e) g k (ms f)) (pr (lra_do (lra_ex c) g k (ms f)) I)) (lra_one f (lra_let f (ll_isFalse x) O)) N S Z B) \/
			E. x E. t E. g E. k E. f E. v (X = lra_name x t g k f v /\
			Y = lra_st (pr (lra_do t f k (ms f)) (pr (lra_leave N S) I)) (lra_let f (ll_bind g v) O) (lt_add N x) (lpr_args (lm_qArg x lm_qEnd) S) Z B)"))
		(def F lra_read ((C Q D N S class)) class #"pr (pr C Q) (pr D (pr N S))")
		(def F lra_rowBlock ((X I O N S Z B Y class) (dummy n t w c q r d m b p j x set)) wff
			(flat #"E. n E. t E. w (X = lra_rest n t w /\ Y = lra_st (pr w (pr (lra_end n t O) I)) mz N S Z B) \/
			E. n E. c E. q E. r E. t E. d (((X = lra_body n c q r t d /\ lra_takes c) /\ (lpg_takes q c r /\ ~ E. x pr n x e. B)) /\
			Y = lra_st (pr (lra_do (lra_ex d) mz u1 u2) (pr (lra_leave N S) (pr (lra_end n lpd_body O) I))) mz (lt_both N t) (lpr_args r S) Z
			(yb_set B n (lra_read c q d (lt_both N t) S))) \/
			E. m E. t (X = lra_leave m t /\ Y = lra_st I O m t Z B) \/
			E. b E. t E. p E. j ((X = lra_end b t p /\ O = lra_got j) /\ ((pNat b /\ ~ E. x pr b x e. Z) /\ Y = lra_st I p N S (yb_set Z b (pr t j)) B))"))
		(def F lra_step ((X Y class) (dummy w i o n s z b set)) wff
			(flat #"E. w E. i E. o E. n E. s E. z E. b (X = lra_st (pr w i) o n s z b /\
			(lra_rowCut w i o n s z b Y \/ lra_rowDo w i o n s z b Y \/ lra_rowArgs w i o n s z b Y \/ lra_rowValue w i o n s z b Y \/ lra_rowBlock w i o n s z b Y))"))
		(define ends-rule
			(flat #"
			E. o E. n E. s y = lra_st mz o n s Z B \/ E. x E. z ((z e. i /\ lra_step x z) /\ y = x)"))
		(def F lra_endsRule ((Z B class) (dummy i y o n s x z set)) class
			(rule ends-rule))
		(def F lra_ends ((Z B X class)) wff #"sx_ind (lra_endsRule Z B) X")
		(def F lra_start ((L class)) class #"lra_st (pr (lra_do (lra_fm L) mz u1 u2) (pr (lra_end mz lpd_body mz) mz)) mz mz mz mz mz")
	))
