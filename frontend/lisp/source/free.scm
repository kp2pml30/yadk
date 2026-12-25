(define-library (frontend lisp source free)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source primitives) F) frontend/lisp/source/primitives:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free"))
		(import-unit F frontend/lisp/source/primitives:F)
		(def F lf_sus ((E G class)) class #"pr (Tb0 (Tb0 (Tb1 u1))) (pr E G)")
		(def F lf_put ((S V L M class)) class #"pr (pr S V) (pr L M)")
		(def F lf_putRule ((dummy i y s v a l m set)) class
			(flat #"relationClass i y (E. s E. v (y = lf_put s v s v \/
				E. l y = lf_put s v (lm_pair s l) (lm_pair v l) \/
				E. a E. l E. m (lf_put s v l m e. i /\ y = lf_put s v (lm_pair a l) (lm_pair a m))))"))
		(def F lf_inList ((S V L M class)) wff #"sx_ind lf_putRule (lf_put S V L M)")
		(def F lf_inArgs ((S V A B class)) wff
			#"lf_inList S V A B \/ (A = lm_one (lp_typed ln_utf8 S) /\ B = lm_one (lp_typed ln_utf8 V))")
		(def F lf_inCall ((F S V A B class) (dummy g l m set)) wff
			(flat #"E. l E. m (lf_inList S V l m /\ (
				(F = lm_prim lp_ofList /\ (A = lm_one l /\ B = lm_one m)) \/ E. g (F = lm_apply /\ (A = lp_two g l /\ B = lp_two g m)))) \/
				E. g (F = lm_prim g /\ lf_inArgs S V A B)"))
		(def F lf_inAction ((S V A B class) (dummy n a b set)) wff
			(flat #"E. n (A = lp_typed n S /\ B = lp_typed n V) \/
				E. a (A = la_op S a /\ B = la_op V a) \/ E. n E. a E. b (lf_inArgs S V a b /\ (A = la_op n a /\ B = la_op n b))"))
		(def F lf_looks ((S V T U class) (dummy f a b k set)) wff
			(flat #"E. a E. k ((T = lm_ap S a k /\ U = lm_ap V a k) \/
				E. f E. b (lf_inCall f S V a b /\ (T = lm_ap f a k /\ U = lm_ap f b k)) \/
				E. b (lf_inAction S V a b /\ (T = lm_rt (lm_one a) (pr lm_kRun k) /\ U = lm_rt (lm_one b) (pr lm_kRun k))))"))
		(def F lf_kLook ((S T class)) class #"pr u8 (pr S T)")
		(def F lf_lazyStep ((S T class) (dummy a b e g k r t u v set)) wff
			(flat #"E. a E. b E. g E. k (S = lm_ev (lm_arg a b) g k /\ T = lm_ev b g (pr (lm_kRest (lf_sus a g)) k)) \/
				E. e E. g E. k (S = lm_rt (lm_one (lf_sus e g)) k /\ T = lm_ev e g k) \/
				E. e E. g E. u (lf_looks (lf_sus e g) mz S u /\ T = lm_ev e g (pr (lf_kLook (lf_sus e g) S) mz)) \/
				E. r E. t E. v (S = lm_rt (lm_one v) (pr (lf_kLook r t) mz) /\ (~ E. e E. g v = lf_sus e g /\ lf_looks r v t T))"))
		(def F lf_holds ((A class) (dummy e g b set)) wff #"E. e E. g E. b lf_inList (lf_sus e g) mz A b")
		(def F lf_early ((S class) (dummy a b c e g h k n set)) wff
			(flat #"E. e E. g E. k (S = lm_rt (lm_one (lf_sus e g)) k /\ E. b E. c E. h E. n (k = pr (lm_kIf b c h) n \/ k = pr (lm_kSeq b h) n)) \/
				E. n E. a E. k ((S = lm_ap (lm_prim n) a k /\ ~ (n = lp_cons \/ n = lp_type)) /\ lf_holds a) \/
				E. n E. a E. k (S = lm_rt (lm_one (la_op n a)) (pr lm_kRun k) /\ lf_holds a)"))
		(def F lf_go ((P O S E T class)) wff #"(~ lf_early S /\ lm_go P O S E T) \/ (E = mz /\ lf_lazyStep S T)")
		(def F lf_fails ((P O S class) (dummy e t set)) wff #"(~ S = mz /\ ~ E. e E. t lf_go P O S e t) \/ E. e lm_primStep P S e mz")
		(def F lf_step ((P O class) (dummy s y e t m n set)) class
			(flat #"relationClass s y (E. e E. t (y = pr e t /\ (lf_go P O s e t \/
				t = mz /\ (lf_fails P O s /\ E. m E. n (bytes_seq m n /\ e = lm_err m) \/ ~ s = mz /\ e = lm_gaveUp))))"))
		(def F lf_limited ((P O E class)) class #"traces (lm_start E) (lf_step P O)")))
