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
		(def F yl_value () class #"pr (Tb1 u1) mz")
		(def F yl_env () class #"pr u4 mz")
		(def F yl_cont () class #"pr (Tb1 u2) mz")
		(def F yl_args ((A class)) class #"pr mz A")
		(def F yl_group ((R class)) class #"pr u1 R")
		(def F yl_dropRule ((dummy i y v a j t set)) class
			#"relationClass i y (E. a y = pr a (pr mz a) \/ E. v E. a E. j E. t (pr a (pr j t) e. i /\ y = pr (lm_pair v a) (pr (pAdd j u1) t)))")
		(def F yl_drop ((A I T class)) wff #"sx_ind yl_dropRule (pr A (pr I T))")
		(def F yl_look ((G I J V class) (dummy t a u r n b set)) wff
			#"E. t (E. a E. u (yl_drop G I (lm_pair (yl_args a) t) /\ yl_drop a J (lm_pair V u)) \/ E. r E. n E. b (yl_drop G I (lm_pair (yl_group r) t) /\ (pr J (pr n b) e. r /\ V = lm_clo n b r t)))")
		(def F yl_within ((R G H class)) wff #"R = mz /\ H = G \/ ~ R = mz /\ H = lm_pair (yl_group R) G")
		(def F yl_enters ((P B D K class)) wff #"pr B (pr (yb_types D) K) e. P")
		(def F yl_entry ((G K class)) class #"yb_set (yb_set mz mz (pr yl_env G)) u1 (pr yl_cont K)")
		(def F yl_resume ((D V class)) class #"yb_set D mz (pr yl_value V)")
		(def F yl_const ((V class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr mz V)")
		(def F yl_var ((G I J class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr u1 (pr G (pr I J)))")
		(def F yl_closure ((N B G class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr u2 (pr N (pr B G)))")
		(def F yl_rec ((R G class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr (Tb1 u1) (pr R G))")
		(def F yl_frame ((B A class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr u4 (pr B A))")
		(def F yl_isFalse ((X class)) class #"pr (Tb1 (Tb1 (Tb1 u1))) (pr (Tb1 u2) X)")
		(def F yl_return ((K X class)) class #"pr (Tb1 (Tb0 (Tb1 u1))) (pr K X)")
		(def F yl_apply ((F L K class)) class #"pr (Tb0 (Tb1 (Tb1 u1))) (pr F (pr L K))")
		(def F yl_op ((P D F V class) (dummy v g e i j n b k r a x z set)) wff
			#"E. v (F = yl_const v /\ V = pr yl_value v) \/ E. g E. e (yb_at D g yl_env e /\ (E. i E. j E. v (F = yl_var g i j /\ (yl_look e i j v /\ V = pr yl_value v)) \/ E. n E. b E. k (F = yl_closure n b g /\ (yl_enters P b (yl_entry mz mz) k /\ V = pr yl_value (lm_clo n b mz e))) \/ E. r (F = yl_rec r g /\ (A. i A. n A. b (pr i (pr n b) e. r -> E. k yl_enters P b (yl_entry mz mz) k) /\ V = pr yl_env (lm_pair (yl_group r) e))))) \/ E. b E. a E. k (F = yl_frame b a /\ (((yb_argsOk D a /\ ~ E. x pr mz x e. a) /\ yl_enters P b (yl_resume (yb_args D a) mz) k) /\ V = pr yl_cont (pr b (yb_args D a)))) \/ E. x E. v E. z (F = yl_isFalse x /\ (yb_at D x yl_value v /\ (V = pr (yb_bv u1) z /\ (v = lm_false /\ z = u1 \/ ~ v = lm_false /\ z = mz))))")
		(def F yl_listRule ((D class) (dummy i y x l v a set)) class
			#"relationClass i y (y = pr mz lm_nil \/ E. x E. l E. v E. a ((pr l a e. i /\ yb_at D x yl_value v) /\ y = pr (pr x l) (lm_pair v a)))")
		(def F yl_list ((D L A class)) wff #"sx_ind (yl_listRule D) (pr L A)")
		(def F yl_run ((D K class)) class #"pr mz (pr D K)")
		(def F yl_runStep ((P S T class) (dummy d x f j v c m a l k g set)) wff
			#"E. d (E. x E. f E. j E. v (S = yl_run d (yb_let x f j) /\ (yl_op P d f v /\ T = yl_run (yb_set d x v) j)) \/ E. c E. j E. m (S = yl_run d (yb_branch c j m) /\ (yb_at d c (yb_bv u1) u1 /\ T = yl_run d j \/ yb_at d c (yb_bv u1) mz /\ T = yl_run d m)) \/ E. c E. x E. k E. v (S = yl_run d (yl_return c x) /\ ((yb_at d c yl_cont k /\ yb_at d x yl_value v) /\ T = lm_rt (lm_one v) k)) \/ E. f E. l E. c E. k E. v E. a (S = yl_run d (yl_apply f l c) /\ ((yb_at d c yl_cont k /\ (yb_at d f yl_value v /\ yl_list d l a)) /\ T = lm_ap v a k)))")
		(def F yl_rtStep ((P S T class) (dummy v b d j set)) wff
			#"E. v E. b E. d E. j (S = lm_rt (lm_one v) (pr b d) /\ (yl_enters P b (yl_resume d v) j /\ T = yl_run (yl_resume d v) j))")
		(def F yl_apStep ((P S T class) (dummy n b r g a k h j set)) wff
			#"E. n E. b E. r E. g E. a E. k E. h E. j (S = lm_ap (lm_clo n b r g) a k /\ ((yl_drop a n lm_nil /\ yl_within r g h) /\ (yl_enters P b (yl_entry (lm_pair (yl_args a) h) k) j /\ T = yl_run (yl_entry (lm_pair (yl_args a) h) k) j)))")
		(def F yl_go ((Q P S E T class)) wff #"E = mz /\ (yl_runStep P S T \/ yl_rtStep P S T \/ yl_apStep P S T) \/ lm_primStep Q S E T")
		(def F yl_goes ((Q P S class) (dummy e t set)) wff #"E. e E. t yl_go Q P S e t")
		(def F yl_hands ((S class) (dummy g a k set)) wff #"E. a E. k (S = lm_rt a k \/ E. g S = lm_ap g a k)")
		(def F yl_step ((Q P class) (dummy s y e t m n set)) class
			#"relationClass s y (E. e E. t (y = pr e t /\ (yl_go Q P s e t \/ ((yl_hands s /\ ~ yl_goes Q P s) /\ (E. m E. n (bytes_seq m n /\ e = lm_err m) /\ t = mz)) \/ (yl_goes Q P s \/ yl_hands s) /\ (e = lm_gaveUp /\ t = mz))))")
		(def F yl_start ((A P class) (dummy s a k set)) class
			#"{s | E. a E. k (a ec. A /\ (yl_enters P mz (yl_entry (lm_one (yl_args (lm_one a))) mz) k /\ s = yl_run (yl_entry (lm_one (yl_args (lm_one a))) mz) k))}")
		(def F yl_traces ((Q A P class)) class #"traces (yl_start A P) (yl_step Q P)")))
