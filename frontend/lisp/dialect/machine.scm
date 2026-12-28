(define-library (frontend lisp dialect machine)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:)
		(prefix (only (model yair bottom machine) F) model/yair/bottom/machine:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/dialect/machine"))
		(import-unit F frontend/lisp/source/primitives:F)
		(import-unit F model/yair/bottom/machine:F)
		(def F ll_value () class #"pr (Tb1 u1) mz")
		(def F ll_env () class #"pr u4 mz")
		(def F ll_cont () class #"pr (Tb1 u2) mz")
		(def F ll_args ((A class)) class #"pr mz A")
		(def F ll_group ((R class)) class #"pr u1 R")
		(def F ll_dropRule ((dummy i y v a j t set)) class
			#"relationClass i y (E. a y = pr a (pr mz a) \/ E. v E. a E. j E. t (pr a (pr j t) e. i /\ y = pr (lm_pair v a) (pr (pAdd j u1) t)))")
		(def F ll_drop ((A I T class)) wff #"sx_ind ll_dropRule (pr A (pr I T))")
		(def F ll_count ((R N class)) class #"pr R N")
		(def F ll_takesRule ((dummy i y v a r n c set)) class
			#"relationClass i y (y = pr lm_nil (pr (ll_count mz mz) lm_nil) \/ E. a y = pr a (pr (ll_count u1 mz) (lm_one a)) \/ E. v E. a E. r E. n E. c (pr a (pr (ll_count r n) c) e. i /\ y = pr (lm_pair v a) (pr (ll_count r (pAdd n u1)) (lm_pair v c))))")
		(def F ll_takes ((A N C class)) wff #"sx_ind ll_takesRule (pr A (pr N C))")
		(def F ll_look ((G I J V class) (dummy t a u r n b set)) wff
			#"E. t (E. a E. u (ll_drop G I (lm_pair (ll_args a) t) /\ ll_drop a J (lm_pair V u)) \/ E. r E. n E. b (ll_drop G I (lm_pair (ll_group r) t) /\ (pr J (pr n b) e. r /\ V = lm_clo n b r t)))")
		(def F ll_within ((R G H class)) wff #"R = mz /\ H = G \/ ~ R = mz /\ H = lm_pair (ll_group R) G")
		(def F ll_enters ((P B D K class)) wff #"pNat B /\ pr B (pr (yb_types D) K) e. P")
		(def F ll_entry ((G K class)) class #"yb_set (yb_set mz mz (pr ll_env G)) u1 (pr ll_cont K)")
		(def F ll_resume ((D V class)) class #"yb_set D mz (pr ll_value V)")
		(def F ll_const ((V class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr mz V)")
		(def F ll_var ((G I J class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr u1 (pr G (pr I J)))")
		(def F ll_closure ((N B G class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr u2 (pr N (pr B G)))")
		(def F ll_rec ((R G class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr (Tb1 u1) (pr R G))")
		(def F ll_frame ((B A class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr u4 (pr B A))")
		(def F ll_isFalse ((X class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr (Tb1 u2) X)")
		(def F ll_bind ((G X class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr (Tb0 (Tb1 u1)) (pr G X))")
		(def F ll_return ((K X class)) class #"pr (Tb1 (Tb0 (Tb1 u1))) (pr K X)")
		(def F ll_apply ((F L K class)) class #"pr (Tb0 (Tb1 (Tb1 u1))) (pr F (pr L K))")
		(def F ll_op ((P D F V class) (dummy v g e i j n b k r a x z set)) wff
			#"E. v (F = ll_const v /\ V = pr ll_value v) \/ E. g E. e (yb_at D g ll_env e /\ (E. i E. j E. v (F = ll_var g i j /\ (ll_look e i j v /\ V = pr ll_value v)) \/ E. n E. b E. k (F = ll_closure n b g /\ (ll_enters P b (ll_entry mz mz) k /\ V = pr ll_value (lm_clo n b mz e))) \/ E. r (F = ll_rec r g /\ (A. i A. n A. b (pr i (pr n b) e. r -> E. k ll_enters P b (ll_entry mz mz) k) /\ V = pr ll_env (lm_pair (ll_group r) e))) \/ E. x E. v (F = ll_bind g x /\ (yb_at D x ll_value v /\ V = pr ll_env (lm_pair (ll_args (lm_one v)) e))))) \/ E. b E. a E. k (F = ll_frame b a /\ (((yb_argsOk D a /\ ~ E. x pr mz x e. a) /\ ll_enters P b (ll_resume (yb_args D a) mz) k) /\ V = pr ll_cont (pr b (yb_args D a)))) \/ E. x E. v E. z (F = ll_isFalse x /\ (yb_at D x ll_value v /\ (V = pr (yb_bv u1) z /\ (v = lm_false /\ z = u1 \/ ~ v = lm_false /\ z = mz))))")
		(def F ll_listRule ((D class) (dummy i y x l v a set)) class
			#"relationClass i y (y = pr mz lm_nil \/ E. x E. l E. v E. a ((pr l a e. i /\ yb_at D x ll_value v) /\ y = pr (pr x l) (lm_pair v a)))")
		(def F ll_list ((D L A class)) wff #"sx_ind (ll_listRule D) (pr L A)")
		(def F ll_run ((D K class)) class #"pr mz (pr D K)")
		(def F ll_runStep ((P S T class) (dummy d x f j v c m a l k g set)) wff
			#"E. d (E. x E. f E. j E. v (S = ll_run d (yb_let x f j) /\ (ll_op P d f v /\ T = ll_run (yb_set d x v) j)) \/ E. c E. j E. m (S = ll_run d (yb_branch c j m) /\ (yb_at d c (yb_bv u1) u1 /\ T = ll_run d j \/ yb_at d c (yb_bv u1) mz /\ T = ll_run d m)) \/ E. c E. x E. k E. v (S = ll_run d (ll_return c x) /\ ((yb_at d c ll_cont k /\ yb_at d x ll_value v) /\ T = lm_rt (lm_one v) k)) \/ E. f E. l E. c E. k E. v E. a (S = ll_run d (ll_apply f l c) /\ ((yb_at d c ll_cont k /\ (yb_at d f ll_value v /\ ll_list d l a)) /\ T = lm_ap v a k)))")
		(def F ll_rtStep ((P S T class) (dummy v b d j set)) wff
			#"E. v E. b E. d E. j (S = lm_rt (lm_one v) (pr b d) /\ (ll_enters P b (ll_resume d v) j /\ T = ll_run (ll_resume d v) j))")
		(def F ll_apStep ((P S T class) (dummy n b r g a k c h j set)) wff
			#"E. n E. b E. r E. g E. a E. k E. c E. h E. j (S = lm_ap (lm_clo n b r g) a k /\ ((ll_takes a n c /\ ll_within r g h) /\ (ll_enters P b (ll_entry (lm_pair (ll_args c) h) k) j /\ T = ll_run (ll_entry (lm_pair (ll_args c) h) k) j)))")
		(def F ll_thenStep ((S T class) (dummy v f k set)) wff
			#"E. v E. f E. k (S = lm_rt (lm_one v) (pr (lm_kThen f) k) /\ T = lm_ap f (lm_one v) (pr lm_kRun k))")
		(def F ll_go ((Q O P S E T class)) wff
			#"(E = mz /\ ((ll_runStep P S T \/ ll_rtStep P S T) \/ (ll_apStep P S T \/ ll_thenStep S T)) \/ lm_primStep Q S E T) \/ (lm_runStep O S E T \/ lm_endStep S E T)")
		(def F ll_goes ((Q O P S class) (dummy e t set)) wff #"E. e E. t ll_go Q O P S e t")
		(def F ll_hands ((S class) (dummy g a k set)) wff #"E. a E. k (S = lm_rt a k \/ E. g S = lm_ap g a k)")
		(def F ll_step ((Q O P class) (dummy s y e t m n set)) class
			#"relationClass s y (E. e E. t (y = pr e t /\ (ll_go Q O P s e t \/ ((ll_hands s /\ ~ ll_goes Q O P s) /\ (E. m E. n (bytes_seq m n /\ e = lm_err m) /\ t = mz)) \/ (ll_goes Q O P s \/ ll_hands s) /\ (e = lm_gaveUp /\ t = mz))))")
		(def F ll_first () class #"ll_entry lm_nil (pr lm_kRun mz)")
		(def F ll_start ((P class) (dummy s k set)) class #"{s | E. k (ll_enters P mz ll_first k /\ s = ll_run ll_first k)}")
		(def F ll_traces ((Q O P class)) class #"traces (ll_start P) (ll_step Q O P)")))
