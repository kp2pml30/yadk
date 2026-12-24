(define-library (frontend lisp source machine)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend lisp source values) F) frontend/lisp/source/values:))
	(export F flat)
	(begin
		# a formula written on more lines, without its tabs, which are no white space in MM0
		(define (flat s) (list->string (remove (λ (c) (eq? c #\tab)) (string->list s))))
		(define F (unit "frontend/lisp/source/machine"))
		(import-unit F frontend/lisp/source/values:F)
		(def F lm_var ((X class)) class #"pr mz X")
		(def F lm_const ((V class)) class #"pr u1 V")
		(def F lm_lam ((Q B class)) class #"pr u2 (pr Q B)")
		(def F lm_rec ((R B class)) class #"pr (Tb1 u1) (pr R B)")
		(def F lm_if ((A B C class)) class #"pr u4 (pr A (pr B C))")
		(def F lm_call ((A class)) class #"pr (Tb1 u2) A")
		(def F lm_end () class #"pr (Tb0 (Tb1 u1)) mz")
		(def F lm_arg ((A B class)) class #"pr (Tb1 (Tb1 u1)) (pr A B)")
		(def F lm_seq ((A B class)) class #"pr u8 (pr A B)")
		(def F lm_qEnd () class #"pr mz mz")
		(def F lm_qRest ((X class)) class #"pr u1 X")
		(def F lm_qArg ((X Q class)) class #"pr u2 (pr X Q)")
		(def F lm_bind ((Q A G H class)) class #"pr (pr Q A) (pr G H)")
		(def F lm_bindRule ((dummy i y x q v a g h set)) class
			#"relationClass i y (E. g (y = lm_bind lm_qEnd lm_nil g g) \/ E. x E. a E. g (y = lm_bind (lm_qRest x) a g (yb_set g x a)) \/ E. x E. q E. v E. a E. g E. h (lm_bind q a (yb_set g x v) h e. i /\ y = lm_bind (lm_qArg x q) (lm_pair v a) g h))")
		(def F lm_binds ((Q A G H class)) wff #"sx_ind lm_bindRule (lm_bind Q A G H)")
		(def F lm_listRule ((dummy i y v a set)) class #"relationClass i y (y = lm_nil \/ E. v E. a (a es. i /\ y = lm_pair v a))")
		(def F lm_isList ((A class)) wff #"sx_ind lm_listRule A")
		(def F lm_recEnv ((R G class) (dummy x v q b p set)) class
			#"relationClass x v (E. q E. b (pr x (pr q b) e. R /\ v = lm_clo q b R G) \/ ~ E. p pr x p e. R /\ pr x v e. G)")
		(def F lm_ev ((E G K class)) class #"pr mz (pr E (pr G K))")
		(def F lm_rt ((A K class)) class #"pr u1 (pr A K)")
		(def F lm_ap ((F A K class)) class #"pr u2 (pr F (pr A K))")
		(def F lm_kCall () class #"pr mz mz")
		(def F lm_kIf ((B C G class)) class #"pr u1 (pr B (pr C G))")
		(def F lm_kArg ((B G class)) class #"pr u2 (pr B G)")
		(def F lm_kRest ((V class)) class #"pr (Tb1 u1) V")
		(def F lm_kRecv ((F class)) class #"pr u4 F")
		(def F lm_kSeq ((B G class)) class #"pr (Tb1 u2) (pr B G)")
		(def F lm_kRun () class #"pr (Tb0 (Tb1 u1)) mz")
		(def F lm_kThen ((F class)) class #"pr (Tb1 (Tb1 u1)) F")
		(def F lm_evStep ((S T class) (dummy x a b c r g k set)) wff
			(flat #"E. g E. k (
				E. x E. a (S = lm_ev (lm_var x) g k /\ (pr x a e. g /\ T = lm_rt (lm_one a) k)) \/
				E. a (S = lm_ev (lm_const a) g k /\ T = lm_rt (lm_one a) k) \/
				E. a E. b (S = lm_ev (lm_lam a b) g k /\ T = lm_rt (lm_one (lm_clo a b mz g)) k) \/
				E. r E. b (S = lm_ev (lm_rec r b) g k /\ T = lm_ev b (lm_recEnv r g) k) \/
				E. a E. b E. c (S = lm_ev (lm_if a b c) g k /\ T = lm_ev a g (pr (lm_kIf b c g) k)) \/
				E. a (S = lm_ev (lm_call a) g k /\ T = lm_ev a g (pr lm_kCall k)) \/
				S = lm_ev lm_end g k /\ T = lm_rt (lm_one lm_nil) k \/
				E. a E. b (S = lm_ev (lm_arg a b) g k /\ T = lm_ev a g (pr (lm_kArg b g) k)) \/
				E. a E. b (S = lm_ev (lm_seq a b) g k /\ T = lm_ev a g (pr (lm_kSeq b g) k)))"))
		(def F lm_rtStep ((S T class) (dummy a b c f g v k set)) wff
			(flat #"E. v E. k (
				E. f E. a (S = lm_rt (lm_one v) (pr lm_kCall k) /\ (v = lm_pair f a /\ T = lm_ap f a k)) \/
				E. b E. c E. g (S = lm_rt (lm_one v) (pr (lm_kIf b c g) k) /\
					(~ v = lm_false /\ T = lm_ev b g k \/ v = lm_false /\ T = lm_ev c g k)) \/
				E. b E. g (S = lm_rt (lm_one v) (pr (lm_kArg b g) k) /\ T = lm_ev b g (pr (lm_kRest v) k)) \/
				E. a (S = lm_rt (lm_one v) (pr (lm_kRest a) k) /\ T = lm_rt (lm_one (lm_pair a v)) k) \/
				E. f (S = lm_rt v (pr (lm_kRecv f) k) /\ T = lm_ap f v k) \/
				E. b E. g (S = lm_rt (lm_one v) (pr (lm_kSeq b g) k) /\ T = lm_ev b g k) \/
				E. f (S = lm_rt (lm_one v) (pr (lm_kThen f) k) /\ T = lm_ap f (lm_one v) (pr lm_kRun k)))"))
		(def F lm_apStep ((S T class) (dummy a b f q r g h k set)) wff
			(flat #"E. a E. k (
				E. q E. b E. r E. g E. h (S = lm_ap (lm_clo q b r g) a k /\ (lm_binds q a (lm_recEnv r g) h /\ T = lm_ev b h k)) \/
				S = lm_ap lm_values a k /\ T = lm_rt a k \/
				E. f E. b (S = lm_ap lm_cwv (lm_pair f (lm_one b)) k /\ T = lm_ap f lm_nil (pr (lm_kRecv b) k)) \/
				E. f (S = lm_ap lm_apply (lm_pair f (lm_one a)) k /\ (lm_isList a /\ T = lm_ap f a k)))"))
		(def F lm_primStep ((P S E T class) (dummy n a v k set)) wff
			#"E. n E. a E. v E. k ((S = lm_ap (lm_prim n) a k /\ pr n (pr a (pr E v)) e. P) /\ (v = mz /\ T = mz \/ ~ v = mz /\ T = lm_rt v k))")
		(def F lm_runStep ((O S E T class) (dummy v k m f n a w set)) wff
			(flat #"E. v E. k (S = lm_rt (lm_one v) (pr lm_kRun k) /\ (
				E. w (v = la_pure w /\ (E = mz /\ T = lm_rt (lm_one w) k)) \/
				E. m E. f (v = la_bind m f /\ (E = mz /\ T = lm_rt (lm_one m) (pr lm_kRun (pr (lm_kThen f) k)))) \/
				E. n E. a E. w (v = la_op n a /\ (pr n (pr a (pr E w)) e. O /\ (w = mz /\ T = mz \/ ~ w = mz /\ T = lm_rt w k)))))"))
		(def F lm_ok () class #"pr mz mz")
		(def F lm_endStep ((S E T class) (dummy v set)) wff #"E. v (S = lm_rt (lm_one v) mz /\ (E = lm_ok /\ T = mz))")
		(def F lm_go ((P O S E T class)) wff
			#"(E = mz /\ (lm_evStep S T \/ lm_rtStep S T \/ lm_apStep S T) \/ lm_primStep P S E T) \/ (lm_runStep O S E T \/ lm_endStep S E T)")
		(def F lm_err ((M class)) class #"pr u1 M")
		(def F lm_step ((P O class) (dummy s y e t f u m n set)) class
			#"relationClass s y (E. e E. t (y = pr e t /\ (lm_go P O s e t \/ (~ s = mz /\ ~ E. f E. u lm_go P O s f u) /\ (E. m E. n (bytes_seq m n /\ e = lm_err m) /\ t = mz))))")
		(def F lm_quiet ((P class) (dummy s t set)) class #"relationClass s t (pr s (pr mz t) e. lm_step P mz)")
		(def F lm_gives ((P E V class) (dummy s t n set)) wff
			#"E. s E. t E. n ((s = lm_ev E mz mz /\ t = lm_rt (lm_one V) mz) /\ foldVal s (lm_quiet P) n t)")
		(def F lm_start ((E class) (dummy s set)) class #"{s | s = lm_ev E mz (pr lm_kRun mz)}")
		(def F lm_traces ((P O E class)) class #"traces (lm_start E) (lm_step P O)")
		(def F lm_gaveUp () class #"pr u4 mz")
		(def F lm_stepLimited ((P O class) (dummy s y set)) class
			#"relationClass s y (pr s y e. lm_step P O \/ ~ s = mz /\ y = pr lm_gaveUp mz)")
		(def F lm_limited ((P O E class)) class #"traces (lm_start E) (lm_stepLimited P O)")))
