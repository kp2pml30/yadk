# The relation between a compiled program and its source
(define-library (frontend sx baseline proof sim)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend sx baseline proof routines) F) frontend/sx/baseline/proof/routines:)
		(prefix (only (frontend sx baseline proof queue) F) frontend/sx/baseline/proof/queue:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim"))
		(import-unit F frontend/sx/baseline/proof/routines:F)
		(import-unit F frontend/sx/baseline/proof/queue:F)

		(def F sks_envRule ((dummy i y x v u g e z set)) class
			#"relationClass i y (E. z y = pr sx_vNone (pr mz z) \/ E. x E. v E. u E. g E. z (pr v (pr g z) e. i /\ y = pr (sx_vHas x v) (pr (yb_set g (natv x) u) (pr (skd_val u) z))) \/ E. v E. e E. g E. z (pr v (pr g z) e. i /\ y = pr (sx_vAnon v) (pr g (pr e z))))")
		(def F sks_env ((V G Z class)) wff #"sx_ind sks_envRule (pr V (pr G Z))")
		(def F sks_doneRule ((Y D class) (dummy i y j v z c set)) class
			#"relationClass i y (y = pr mz (pr Y D) \/ E. j E. v E. z E. c (pr j (pr z c) e. i /\ y = pr (ms j) (pr (pr (skd_val v) z) (pr (sxm_kRest v) c))))")
		(def F sks_done ((Y D J Z C class)) wff #"sx_ind (sks_doneRule Y D) (pr J (pr Z C))")
		(def F sks_head ((A H K C class) (dummy t w f a set)) wff
			#"E. t E. w (H = sx_hCon w /\ ((natv w = pAdd (pMul u100 t) K /\ ((pNat t /\ paLT t u10000) /\ paLT K u100)) /\ C = sxm_kCon t)) \/ E. f E. a (H = sx_hCall f a /\ ((natv a = K /\ sk_nth A f = sx_Some a) /\ C = sxm_kCall (natv f)))")
		(def F sks_args ((A V O H G Z N Y D C class) (dummy j h set)) wff
			#"E. j E. h ((sks_env V G Z /\ natv (sk_size V) = pAdd (natv (sk_size O)) j) /\ (sks_done Y (pr h D) j Z C /\ sks_head A H (pAdd j N) h))")
		(def F sks_node ((K V Z C class)) class #"pr K (pr V (pr Z C))")
		(def F sks_kontRule ((Q A class) (dummy i y k v z c n d u w x l b g r e o h q set)) class
			#"relationClass i y (E. n E. v E. z E. c E. d E. u E. w (y = sks_node (sx_kRet n) v z c /\ ((natv (sk_size v) = pAdd (natv n) d /\ skd_drop d z (pr (skd_ret u) w)) /\ (u = Tb0 (Tb1 u2) /\ (w = mz /\ c = mz) \/ E. x E. k E. l (skq_placed Q A u (sx_dGive (sx_vAnon x) k) l /\ sks_node k x w c e. i)))) \/ E. x E. b E. n E. v E. z E. g E. c (y = sks_node (sx_kLet x b n) v z (pr (sxm_kLet (natv x) (srd_exp b) g) c) /\ (sks_env v g z /\ sks_node (sx_kRet n) v z c e. i)) \/ E. r E. b E. n E. v E. z E. g E. c (y = sks_node (sx_kMatch r b n) v z (pr (sxm_kMatch (srd_rows r) (srd_exp b) g) c) /\ (sks_env v g z /\ sks_node (sx_kRet n) v z c e. i)) \/ E. e E. o E. h E. k E. v E. z E. g E. q E. d E. c (y = sks_node (sx_kArgs e o h k) v z (pr (sxm_kArg (srd_exp e) g) c) /\ (sks_args A v o h g z (ms (natv (sk_count_args e))) q d c /\ sks_node k o q d e. i)))")
		(def F sks_kont ((Q A K V Z C class)) wff #"sx_ind (sks_kontRule Q A) (sks_node K V Z C)")
		(def F sks_from ((M P R class) (dummy x y set)) wff #"A. x A. y (pNat x -> (pr (pAdd P x) y e. M <-> pr x y e. R))")
		(def F sks_past ((M P U G class) (dummy x q j h set)) wff
			#"pNat P /\ A. x A. q A. j (paLT x P -> pr x (pr q j) e. M -> ~ E. h sxm_binds q U G h)")
		(def F sks_fieldsRule ((V Z class) (dummy i y q m f l s w d t a b x set)) class
			#"relationClass i y (y = pr sx_Nil (pr sxm_pNil mz) \/ E. q E. m E. f E. l E. s E. w E. d E. t E. a E. b E. x (((pr l (pr s w) e. i /\ (natv (sk_size V) = pAdd (ms (natv m)) d /\ skd_drop d Z (pr (skd_val (pr t a)) x))) /\ (skd_drop (natv f) a b /\ skd_len (natv (sk_count q)) b)) /\ y = pr (sx_Cons (sx_fields q m f) l) (pr (sxm_pArg (srd_pat q) s) (pr b w))))")
		(def F sks_fields ((V Z L S W class)) wff #"sx_ind (sks_fieldsRule V Z) (pr L (pr S W))")
		(def F sks_asks ((V Z L S W class) (dummy q l s w u x set)) wff
			#"sks_fields V Z L S W \/ E. q E. l E. s E. w E. u E. x ((L = sx_Cons (sx_at q) l /\ sks_fields V Z l s w) /\ (Z = pr (skd_val u) x /\ (S = sxm_pArg (srd_pat q) s /\ W = pr u w)))")

		# -- The states

		(def F sks_eval ((Q A D Z S class) (dummy e v k g c set)) wff
			#"E. e E. v E. k E. g E. c ((D = sx_dEval e v k /\ S = sxm_ev (srd_exp e) g c) /\ (sks_env v g Z /\ sks_kont Q A k v Z c))")
		(def F sks_spine ((Q A D Z S class) (dummy e v o h k g y d c set)) wff
			#"E. e E. v E. o E. h E. k E. g E. y E. d E. c ((D = sx_dArgs e v o h k /\ S = sxm_ev (srd_exp e) g c) /\ (sks_args A v o h g Z (natv (sk_count_args e)) y d c /\ sks_kont Q A k o y d))")
		(def F sks_give ((Q A D Z S class) (dummy v k u z c set)) wff
			#"E. v E. k E. u E. z E. c ((D = sx_dGive (sx_vAnon v) k /\ S = sxm_rt u c) /\ (Z = pr (skd_val u) z /\ sks_kont Q A k v z c))")
		(def F sks_row ((Q A D Z M P B U G C class) (dummy r b v n z set)) wff
			#"E. r E. b E. v E. n E. z (((D = sx_dRows r b (sx_vAnon v) n /\ B = srd_exp b) /\ (Z = pr (skd_val U) z /\ sks_env v G z)) /\ (sks_from M P (srd_rows r) /\ sks_kont Q A (sx_kRet n) v z C))")
		(def F sks_rows ((Q A D Z S class) (dummy m p b u g c set)) wff
			#"E. m E. p E. b E. u E. g E. c (S = sxm_rt u (pr (sxm_kMatch m b g) c) /\ (sks_past m p u g /\ sks_row Q A D Z m p b u g c))")
		(def F sks_pats ((Q A D Z S class) (dummy m p b u g c l v n a f e q j h s w x y d set)) wff
			#"E. m E. p E. b E. u E. g E. c E. l E. v E. n E. a E. f E. e E. q E. j E. h E. s E. w E. x (((D = sx_dPats l v n a f e /\ S = sxm_rt u (pr (sxm_kMatch m b g) c)) /\ ((sks_past m p u g /\ skv_is m p (pr q j)) /\ sxm_nth j b (srd_exp e))) /\ (((sks_env v h Z /\ sks_kont Q A (sx_kRet n) v Z c) /\ (sks_asks v Z l s w /\ A. y (sxm_binds q u g y <-> sxm_binds s w h y))) /\ (skd_drop (natv a) Z x /\ (natv f = Tb1 (Tb1 (Tb1 u1)) \/ E. d E. y (skq_placed Q A (natv f) d y /\ sks_row Q A d x m (ms p) b u g c)))))")
		(def F sks_sim ((Q A D Z S class)) wff
			#"(sks_eval Q A D Z S \/ sks_spine Q A D Z S) \/ (sks_give Q A D Z S \/ (sks_rows Q A D Z S \/ sks_pats Q A D Z S))")
		(def F sks_ran ((X W S class) (dummy s t set)) wff
			#"E. s E. t ((s = sxm_ev (sxm_call mz (sxm_arg (sxm_var mz) sxm_nil)) (yb_set mz mz W) mz /\ t = S) /\ sxm_to (srd_prog X) s t)")
		(def F sks_funs ((X Q A class) (dummy n a q e v l set)) wff
			#"A. n A. a (sx_isNat n /\ sk_nth A n = sx_Some a -> E. q E. e E. v E. l (((sx_isSPat q /\ sx_isSExp e) /\ (pr (natv n) (srd_fun (sx_fun q e)) e. srd_prog X /\ a = sk_count q)) /\ (sk_params q (sx_vAnon sx_vNone) = sx_Some v /\ skq_placed Q A (pAdd (natv sk_first) (natv n)) (sx_dEval e v (sx_kRet (sx_B1 sx_Z))) l)))")
		(def F sks_rel ((X Q A class) (dummy p s b i a f w n d l z t k h m o u set)) class
			#"{p | E. s E. b (p = pr s b /\ E. a E. f E. w (((io_at i (sxm_run (srd_prog X) i) a f /\ sxm_nats a w) /\ b = io_result f mz) /\ E. n E. d E. l E. z E. t (((skq_placed Q A n d l /\ sks_sim Q A d z t) /\ sks_ran X w t) /\ E. k E. h E. m E. o E. u ((skv_is (yod_prog Q) n (pr skl_ends k) /\ skd_stack h o u z) /\ s = yo_state h m (skd_env o u) k))))}")))
