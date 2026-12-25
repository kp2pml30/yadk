# A `#let`: the meaning calls a closure of 1 parameter, and the dialect binds a frame of 1 value. And a body that is cut
(define-library (frontend lisp push binds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push silent) rule)
		(only (frontend lisp push runs) after)
		(prefix (only (frontend lisp push scopes) F) frontend/lisp/push/scopes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/binds"))
		(import-unit F frontend/lisp/push/scopes:F)
		# -- 1 argument for 1 parameter
		(theorem F lqbEndStep ((q a g y i set)) #"(q = lm_qEnd /\ a = lm_nil) /\ y = lm_bind q a g g -> lnBind i y" '(:steps (by decide)))
		(theorem F lqbEnd ((q a g set)) #"q = lm_qEnd /\ a = lm_nil -> lm_binds q a g g" (close-0 'lnBindAt 'lqbEndStep '((q . a) g . g)))
		(theorem F lqbArgStep ((n q v a p b g c h x z y i set))
			(str #"(((((((p = lm_qArg n q /\ b = lm_pair v a) /\ c = yb_set g n v) /\ x = lm_bind q a c h) /\ z = lm_bind q a c h) /\ "
				#"y = lm_bind p b g h) /\ x es. i) /\ z es. i) -> lnBind i y")
			'(:steps (by decide)))
		(theorem F lqbArg ((n q v a p b g c h set))
			#"((p = lm_qArg n q /\ b = lm_pair v a) /\ c = yb_set g n v) /\ lm_binds q a c h -> lm_binds p b g h"
			(close-1 'lnBindAt 'lqbArgStep '((p . b) g . h) 'anl 'anr))
		(theorem F lqbBind ((n v g j set)) #"j = yb_set g n v -> lm_binds (lm_qArg n lm_qEnd) (lm_one v) g j"
			(let ((like (λ (p e) (tr p `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym e)))))))
				`(!! opsUse q1 (La1i ,(tset '(0 . 0))) (!! opsUse a1 (La1i ,(tset '(0 . 0)))
					(!! opsUse p1 (La1i ,(tset '(2 n 0 . 0))) (!! opsUse b1 (La1i ,(tset '(2 v 0 . 0)))
						(mpbid (Lsyl lpiBindsC (iand ,(at 4 3) (iand ,(at 4 4) (iand ,refl ,refl))))
							(Lsyl lqbArg (iand (iand (iand ,(like (at 4 3) (at 4 1)) ,(like (at 4 4) (at 4 2))) ,(up 4))
								(Lsyl lqbEnd (iand ,(at 4 1) ,(at 4 2))))))))))))
		(theorem F lqbOne ((M class) (v w set)) #"lpr_value M v w -> lpr_value M (lm_one v) (lm_one w)"
			`(!! opsUse n1 (La1i ,(tset '(0 . 0)))
				,(let ((is `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr)))))
					`(mpbird (Lsyl lpoValueC (iand ,refl (iand ,is ,is))) (Lsyl lpiPair (iand anl (Lsyl lpiPlain (Lsyl lpyNilPlain anr))))))))
		(theorem F lqbEnv ((M class) (s n z w g h j set))
			#"(lpr_value M z w /\ lpr_env M s g h) /\ j = yb_set h n w -> lpr_env M (lpr_args (lm_qArg n lm_qEnd) s) (lm_pair (ll_args (lm_one z)) g) j"
			`(!! opsUse a1 (La1i ,(tset '(2 z 0 . 0))) (!! opsUse c1 (La1i ,(tset '(2 w 0 . 0))) (!! opsUse q1 (La1i ,(tset '(2 n 0 . 0)))
				(mpbid (Lsyl lpoEnvC (iand ,refl (iand (sylc xPairEq (sylc xPairEq ,refl ,(at 3 3)) ,refl)
						(iand (sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,(at 3 1)) ,refl)) ,refl))))
					(Lsyl lpiArgs (iand
						(iand (mpbird (Lsyl lpoValueC (iand ,refl (iand ,(at 3 1) ,(at 3 2)))) (Lsyl lqbOne ,(fst (fst (up 3))))) ,(snd (fst (up 3))))
						(mpbird (Lsyl lpiBindsC (iand ,(at 3 3) (iand ,(at 3 2) (iand ,refl ,refl)))) (Lsyl lqbBind ,(snd (up 3)))))))))))

		# -- The machine of the meaning: to the value of the name, and with it into the body
		(define name "(lm_qArg n lm_qEnd)")
		(define clo-tree '(3 ((2 n 0 . 0) . b) 0 . g))
		(define clo (str "(lm_clo " name " b mz g)"))
		(define lam (str "(lm_lam " name " b)"))
		(define call (str "(pr (lm_kRest " clo ") (pr lm_kCall k))"))
		(define call-tree `((3 . ,clo-tree) (0 . 0) . k))
		(define waits (str "(pr (lm_kArg lm_end g) " call ")"))
		(define waits-tree `((2 (6 . 0) . g) . ,call-tree))
		# the steps NAMES from 1 state of STATES to the next
		(define (chain u vars names states)
			(if (null? names) u
				(let ((from (car states)) (to (cadr states)))
					(chain (rule u (car names) vars (car from) (cdr from) (car to) (cdr to) "mz = mz") vars (cdr names) (cdr states)))))
		(define called (cons (str "lm_ap " clo " (lm_one v) k") `(2 ,clo-tree (2 v 0 . 0) . k)))
		(define F
			(chain F '(n a b g k) '(lqbGo1 lqbGo2 lqbGo3 lqbGo4 lqbGo5)
				(list
					(cons "lm_ev (lt_let n a b) g k" '(0 (5 7 (2 (2 n 0 . 0) . b) 7 a 6 . 0) g . k))
					(cons (str "lm_ev (lm_arg " lam " (lm_arg a lm_end)) g (pr lm_kCall k)") '(0 (7 (2 (2 n 0 . 0) . b) 7 a 6 . 0) g (0 . 0) . k))
					(cons (str "lm_ev " lam " g (pr (lm_kArg (lm_arg a lm_end) g) (pr lm_kCall k))") '(0 (2 (2 n 0 . 0) . b) g (2 (7 a 6 . 0) . g) (0 . 0) . k))
					(cons (str "lm_rt (lm_one " clo ") (pr (lm_kArg (lm_arg a lm_end) g) (pr lm_kCall k))") `(1 (2 ,clo-tree 0 . 0) (2 (7 a 6 . 0) . g) (0 . 0) . k))
					(cons (str "lm_ev (lm_arg a lm_end) g " call) `(0 (7 a 6 . 0) g . ,call-tree))
					(cons (str "lm_ev a g " waits) `(0 a g . ,waits-tree)))))
		(define F
			(chain F '(v n b g k) '(lqbIn1 lqbIn2 lqbIn3 lqbIn4 lqbIn5)
				(list
					(cons (str "lm_rt (lm_one v) " waits) `(1 (2 v 0 . 0) . ,waits-tree))
					(cons (str "lm_ev lm_end g (pr (lm_kRest v) " call ")") `(0 (6 . 0) g (3 . v) . ,call-tree))
					(cons (str "lm_rt (lm_one lm_nil) (pr (lm_kRest v) " call ")") `(1 (2 (0 . 0) 0 . 0) (3 . v) . ,call-tree))
					(cons (str "lm_rt (lm_one (lm_pair v lm_nil)) " call) `(1 (2 (2 v 0 . 0) 0 . 0) . ,call-tree))
					(cons (str "lm_rt (lm_one (lm_pair " clo " (lm_pair v lm_nil))) (pr lm_kCall k)") `(1 (2 (2 ,clo-tree 2 v 0 . 0) 0 . 0) (0 . 0) . k))
					called)))
		(define F
			(rule F 'lqbIn6 '(v n b g j k) (car called) (cdr called) "lm_ev b j k" '(0 b j . k) (str "(g = lm_recEnv mz g /\\ lm_binds " name " (lm_one v) g j)")))
		(define (steps names p) (fold (λ (p name) `(Lsyl ,name (iand ,p ,refl))) p names))
		(theorem F lqbTo ((Q O Y class) (n a b g k set)) (str "lpuTo Q O Y (lm_ev (lt_let n a b) g k) -> lpuTo Q O Y (lm_ev a g " waits ")")
			(steps '(lqbGo1 lqbGo2 lqbGo3 lqbGo4 lqbGo5) 'Lid))
		(theorem F lqbRun ((Q O Y class) (v n b g j k set))
			(str "(lpuTo Q O Y (lm_rt (lm_one v) " waits ") /\\ lm_recEnv mz g = g) /\\ j = yb_set g n v -> lpuTo Q O Y (lm_ev b j k)")
			`(Lsyl lqbIn6 (iand ,(steps '(lqbIn1 lqbIn2 lqbIn3 lqbIn4 lqbIn5) (fst 'anl)) (iand ,(sym (snd 'anl)) (Lsyl lqbBind anr)))))

		# -- The op, and the names behind it
		(theorem F lqbOut ((P class) (d o g y a z v set))
			#"(o = ll_bind g y /\ (lpoIs d g ll_env a /\ lpoIs d y ll_value z)) /\ ll_op P d o v -> v = pr ll_env (lm_pair (ll_args (lm_one z)) a)"
			(proof (by decide ll_enters (through lpoIsOne) (same lptAtC lptEntersC lpoIsC))))
		(define (bind g y) `(xSetP ,(tset 15) (xSetP ,(tset 6) (xSetP ,g ,y))))
		(define (is-at d x) `(iand ,d (iand ,x (iand ,refl ,refl))))
		(theorem F lqbOutOf ((P D G Y class) (a z v set) (hd #"xSet D") (hg #"xSet G") (hy #"xSet Y"))
			#"(lpoIs D G ll_env a /\ lpoIs D Y ll_value z) /\ ll_op P D (ll_bind G Y) v -> v = pr ll_env (lm_pair (ll_args (lm_one z)) a)"
			`(!! opsUse d1 (La1i hd) (!! opsUse g1 (La1i hg) (!! opsUse y1 (La1i hy) (!! opsUse o1 (La1i ,(bind 'hg 'hy))
				(Lsyl lqbOut (iand
					(iand ,(tr (at 4 4) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 4 2)) ,(sym (at 4 3))))))
						(iand (mpbird (Lsyl lpoIsC ,(is-at (at 4 1) (at 4 2))) ,(fst (fst (up 4)))) (mpbird (Lsyl lpoIsC ,(is-at (at 4 1) (at 4 3))) ,(snd (fst (up 4))))))
					(mpbird (Lsyl lptOpC (iand ,refl (iand ,(at 4 1) (iand ,(at 4 4) ,refl)))) ,(snd (up 4))))))))))
		(theorem F lqbCan ((P D G Y class) (a z set) (hd #"xSet D") (hg #"xSet G") (hy #"xSet Y"))
			#"yb_at D G ll_env a /\ yb_at D Y ll_value z -> lpoCanDo P D (ll_bind G Y)"
			`(!! opsUse d1 (La1i hd) (!! opsUse g1 (La1i hg) (!! opsUse y1 (La1i hy)
				(mpbid (Lsyl lpoCanDoC (iand ,(at 3 1) (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(at 3 2) ,(at 3 3))))))
					(Lsyl lpoBindCan (iand (mpbird (Lsyl lptAtC ,(is-at (at 3 1) (at 3 2))) ,(fst (up 3)))
						(mpbird (Lsyl lptAtC ,(is-at (at 3 1) (at 3 3))) ,(snd (up 3))))))))))
		(theorem F lqbIs ((D X F T class) (a set) (hx #"xSet X") (ht #"xSet T")) #"lpm_fresh D F /\ yb_at D X T a -> lpoIs D X T a"
			`(!! opsUse x1 (La1i hx) (mpbid (Lsyl lpoIsC ,(is-at refl 'anr))
				(Lsyl (!! lpoIsSole z9 ht) (iand ,(fst (up 1)) (mpbird (Lsyl lptAtC ,(is-at refl 'anr)) ,(snd (up 1))))))))
		(define env (tset '(4 . 0)))
		(define value (tset '(3 . 0)))
		(theorem F lqbBound ((P M D G K F Y class) (s u h n z w v j set) (hd #"xSet D") (hg #"xSet G") (hk #"xSet K") (hf #"xSet F") (hy #"xSet Y"))
			(flat #"((lpm_names M D s G K F u h /\ (yb_at D Y ll_value z /\ lpr_value M z w)) /\ j = yb_set h n w) /\ ll_op P D (ll_bind G Y) v ->
				lpm_names M (yb_set D F v) (lpr_args (lm_qArg n lm_qEnd) s) F K (ms F) u j")
			(let* ((names (fst (fst 'anl))) (value-is (snd (fst 'anl))) (then `(Lsyl (lpfNames hg hk) ,names)) (fresh `(Lsyl lpfNamesFresh ,(downs 2 names))))
				`(iand (iand
						,(open `(Lsyl lpyNamesEnv ,names)
							(list '(a1)
								`(!! xPut a2 ,(tset '(2 (0 2 z 0 . 0) . a1)) (iand
									(sylc xElL (sylc xPairEq ,refl ,(tr
											`(Lsyl (lqbOutOf hd hg hy) (iand
												(iand (Lsyl (lqbIs hg ,env) (iand ,fresh ,(fst (at 2 1)))) (Lsyl (lqbIs hy ,value) (iand ,fresh ,(fst (downs 2 value-is)))))
												,(snd (up 2))))
											`(sylc xPairEq ,refl ,(sym 'anr))))
										(La1i (lpnHere hf xSetS)))
									(mpbird (Lsyl lpoEnvC (iand ,refl (iand ,refl (iand anr ,refl))))
										(Lsyl lqbEnv (iand (iand ,(snd (downs 2 value-is)) ,(snd (at 2 1))) ,(snd (fst (up 2))))))))))
						(Lsyl lpyNamesAt ,then))
					(Lsyl lpfNamesFresh ,then))))

		# -- The state before an op, with any value of which the body does Y
		(def F local lqbThen ((P M D F O J Y class) (v set)) wff #"ll_op P D O v -> lpm_does P M (yb_set D F v) J Y \/ lpm_lost P M (yb_set D F v) J Y")
		(def F local lqbOps ((P M D F O J Y class) (dummy v set)) wff #"lpoCanDo P D O /\ A. v lqbThen P M D F O J Y v")
		(theorem F lqbBeforeC ((P M D F O J E G Q K class) (t y set))
			(str #"D = E /\ (F = G /\ (O = Q /\ J = K)) -> "
				#"(t = ll_run D (yb_let F O J) /\ lqbOps P M D F O J y <-> t = ll_run E (yb_let G Q K) /\ lqbOps P M E G Q K y)") (proof (by congr)))
		(theorem F lqbBefore ((P M D F O J class) (t y set) (hd #"xSet D") (hf #"xSet F") (ho #"xSet O") (hj #"xSet J"))
			#"t = ll_run D (yb_let F O J) /\ lqbOps P M D F O J y -> pr t y e. lpm_states P M"
			(with-dummies (b1)
				`(Lsyl lpjOfBefore (!! xPut d1 hd (!! xPut f1 hf (!! xPut o1 ho (!! xPut j1 hj
					(mpbird (Lsyl lqbBeforeC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) ,(up 4)))))))))
		(define contents '(lpm_names lpm_cont lpm_waits lpg_spine lpg_expr (sets lpqMsSet) (same lpcNamesC lpcContC lpcWaitsC lpcSpineC lpoExprC)))
		(theorem F lqbDoes ((P M D S G K F J T class) (u c e h set) (hs #"xSet S") (hg #"xSet G") (hk #"xSet K") (hf #"xSet F"))
			#"(lpm_names M D S G K F u h /\ lpm_cont P M u c) /\ (lpg_expr P M e S G K F J /\ T = lm_ev e h c) -> lpm_does P M D J T"
			`(:steps (by decide ,@contents)))
		(theorem F lqbLet ((P M D G K F Y J class) (s u c h n z w b t j set)
				(hd #"xSet D") (hg #"xSet G") (hk #"xSet K") (hf #"xSet F") (hy #"xSet Y") (hj #"xSet J"))
			(flat #"(t = ll_run D (yb_let F (ll_bind G Y) J) /\ ((lpm_names M D s G K F u h /\ (yb_at D Y ll_value z /\ lpr_value M z w)) /\ j = yb_set h n w)) /\
				(lpm_cont P M u c /\ lpg_expr P M b (lpr_args (lm_qArg n lm_qEnd) s) F K (ms F) J) -> pr t (lm_ev b j c) e. lpm_states P M")
			(let ((held (snd (fst (up 1)))))
				`(!! opsUse y1 (La1i ,(tset '(0 b j . c))) (mpbid (Lsyl lpkPairC anr)
					(Lsyl (lqbBefore hd hf ,(bind 'hg 'hy) hj) (iand ,(fst (fst (up 1))) (iand
						,(open `(Lsyl lpyNamesEnv ,(fst (fst held)))
							(list '(a1) `(Lsyl (lqbCan hd hg hy) (iand ,(fst 'anr) ,(down (fst (snd (fst held))))))))
						(!! iald v1 (exp (orld (Lsyl (lqbDoes ,(tset '((0 2 n 0 . 0) . s)) hf hk (lpqMsSet hf)) (iand
							(iand (Lsyl (lqbBound hd hg hk hf hy) (iand ,(down held) anr)) ,(fst (snd (up 2))))
							(iand ,(snd (snd (up 2))) ,(at 2 1))))))))))))))

		# -- 1 op, a name for its value, and the body goes on
		(theorem F lqbNamesRec ((M D G K F U class) (s h set)) #"lpm_names M D s G K F U h -> lm_recEnv mz h = h"
			(open '(Lsyl lpyNamesEnv Lid) (list '(a1) `(Lsyl lqrEnv ,(snd 'anr)))))
		(define let-tree '((2 (6 . 0) . h) (3 3 ((2 n 0 . 0) . b) 0 . h) (0 . 0) . c))
		(define bound '(smSetSet xSetS (xSetP xSetS xSetS)))
		(theorem F lqbCaseLet ((Q O P M Y class) (d s g k f u h c e n a b o m t set))
			(flat #"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q O Y (lm_ev e h c)) /\ (e = lt_let n a b /\ (lpg_op M s a g o /\
				lpg_expr P M b (lpr_args (lm_qArg n lm_qEnd) s) (ms f) k (ms (ms f)) m))) /\ lpt_let P t d f o (yb_let (ms f) (ll_bind g f) m) -> lpkMeets Q O P M Y t")
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl)))
					(is (fst (snd 'anl))) (op (fst (snd (snd 'anl)))) (rest (snd (snd (snd 'anl)))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl (lpyOpTo ,(tset let-tree)) (iand (iand (iand ,(down op) ,(down names)) ,(fst 'anr))
								(Lsyl lqbTo (mpbid (Lsyl lpyEvC ,(down is)) ,(down runs)))))
							(list '(z0 w0)
								`(!! opsUse j1 (La1i ,bound) (Lsyl (lpkMeet ,(tset '(0 b j1 . c))) (iand
									(Lsyl lqbRun (iand (iand ,(snd (snd (at 3 2))) (Lsyl lqbNamesRec ,(downs 3 names))) anr))
									(Lsyl (lqbLet ,(after 'xSetS) xSetS xSetS smMsSet xSetS xSetS) (iand
										(iand ,(snd (at 3 1)) (iand
											(iand (Lsyl (lpfNames xSetS xSetS) ,(downs 3 names)) (iand (Lsyl lpyHere ,(fst (at 3 2))) ,(fst (snd (at 3 2))))) anr))
										(iand ,(downs 3 cont) ,(downs 3 rest)))))))))))))

		# -- A frame for the value of the name, or for the whole expression
		(define saved `(smSetSet (smSetSet ,(tset 0) ,(tset '(1 . g))) ,(tset '(2 . k))))
		(theorem F lqbCaseLetFrame ((Q O P M Y class) (d s g k f u h c e n a b i l m t set))
			(flat #"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q O Y (lm_ev e h c)) /\ (e = lt_let n a b /\ (lpg_expr P M a s g f (ms f) m /\
				(lpg_block P i (lpg_rest (Tb1 u1)) (yb_let (Tb1 u1) (ll_bind u1 mz) l) /\ lpg_expr P M b (lpr_args (lm_qArg n lm_qEnd) s) (Tb1 u1) u2 u4 l)))) /\
				lpt_let P t d f (ll_frame i (yb_set (yb_set mz u1 g) u2 k)) m -> lpkMeets Q O P M Y t")
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl)))
					(is (fst (snd 'anl))) (goes (fst (snd (snd 'anl)))) (block (fst (snd (snd (snd 'anl))))) (next (snd (snd (snd (snd 'anl))))))
				(open 'anr
					(list '(v0)
						(open `(Lsyl lpyHasNone (iand ,(down names) ,(down cont)))
							(list '(e1)
								`(Lsyl (lpyFramed ,(tset let-tree)) (iand
									(iand (iand ,(downs 2 names) ,(downs 2 goes)) (iand
										(Lsyl lpcLetIn (iand (iand (Lsyl lpcGoes (iand ,(downs 2 block) ,(snd 'anr))) (iand ,(fst (fst (snd 'anr))) ,(downs 2 next))) ,(downs 2 cont)))
										(Lsyl lqbTo (mpbid (Lsyl lpyEvC ,(downs 2 is)) ,(downs 2 runs)))))
									(iand (Lsyl (lpyFrameOf ,saved) (iand ,(fst (fst (fst 'anr))) ,(fst (at 2 1)))) ,(snd (at 2 1)))))))))))
		(theorem F lqbCutC ((P M U V T class)) #"U = V -> (lpm_cut P M U T <-> lpm_cut P M V T)" (proof (by congr)))
		(def F local lqbCutOf ((P M U T B D J class) (dummy v set)) wff #"U = pr B D /\ (lpm_goesOn P B D (Tb1 u1) J /\ A. v lpm_does P M (ll_resume D v) J T)")
		(theorem F lqbCutOfC ((P M U T B D J A E K class)) #"B = A /\ (D = E /\ J = K) -> (lqbCutOf P M U T B D J <-> lqbCutOf P M U T A E K)" (proof (by congr)))
		(theorem F lqbCut ((P M class) (e s j n d u h c y set))
			#"(lpg_block P n (lpg_rest (Tb1 u1)) j /\ lpg_expr P M e s u1 u2 (Tb1 u1) j) /\ ((lpfHolds M s u h c (pr lm_kCall c) d (Tb1 u1) mz /\ lpm_cont P M u c) /\ y = lm_ev e h c) -> lpm_cut P M (pr n d) y"
			(let ((goes `(Lsyl lpcGoes (iand ,(fst 'anl) ,(fst (fst 'anr))))))
				(with-dummies (c1)
					`(!! xPut b1 xSetS (!! xPut d1 xSetS (!! xPut j1 xSetS (mpbird (Lsyl lqbCutOfC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(downs 3
						`(iand ,refl (iand ,goes (!! iald v1 (Lsyl lpaSeq (iand
							(iand (iand ,goes (iand ,(fst (fst (fst (fst 'anr)))) ,(snd 'anl))) ,(snd (fst 'anr))) ,(snd 'anr))))))))))))))
		(theorem F lqbConstOut ((P class) (d o a v set)) #"o = ll_const a /\ ll_op P d o v -> v = pr ll_value a" (proof (by decide ll_enters (same lptAtC lptEntersC))))
		(theorem F lqbNilOf ((P D class) (v set) (hd #"xSet D")) #"ll_op P D (ll_const lm_nil) v -> v = pr ll_value lm_nil"
			`(!! opsUse d1 (La1i hd) (!! opsUse a1 (La1i ,(tset '(0 . 0))) (!! opsUse o1 (La1i ,(tset '(15 0 0 . 0)))
				,(tr
					`(Lsyl lqbConstOut (iand ,(tr (at 3 3) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 3 2)))))
						(mpbird (Lsyl lptOpC (iand ,refl (iand ,(at 3 1) (iand ,(at 3 3) ,refl)))) ,(up 3))))
					`(sylc xPairEq ,refl ,(at 3 2)))))))
		(theorem F lqbNilCan ((P D class) (hd #"xSet D")) #"lpoCanDo P D (ll_const lm_nil)"
			`(ax_mp tru (!! opsUse d1 (La1i hd) (!! opsUse a1 (La1i ,(tset '(0 . 0))) (!! opsUse o1 (La1i ,(tset '(15 0 0 . 0)))
				(mpbid (Lsyl lpoCanDoC (iand ,(at 3 1) ,(at 3 3)))
					(Lsyl lpoConstCan ,(tr (at 3 3) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 3 2))))))))))))
		(def F local lqbLostOf ((P M D J T K F U V class)) wff
			#"J = ll_return K F /\ ((lpoIs D K ll_cont U /\ yb_at D F ll_value V) /\ lpm_cut P M U T)")
		(theorem F lqbLostOfC ((P M D J T K F U V A B C E class))
			#"(K = A /\ F = B) /\ (U = C /\ V = E) -> (lqbLostOf P M D J T K F U V <-> lqbLostOf P M D J T A B C E)" (proof (by congr)))
		(theorem F lqbLost ((P M D T F class) (k u v set) (hf #"xSet F"))
			#"(lpoIs D k ll_cont u /\ yb_at D F ll_value v) /\ lpm_cut P M u T -> lpm_lost P M D (ll_return k F) T"
			(with-dummies (c1)
				`(!! xPut k1 xSetS (!! xPut f1 hf (!! xPut u1 xSetS (!! xPut v1 xSetS
					(mpbird (Lsyl lqbLostOfC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) (iand ,refl ,(up 4)))))))))
		(theorem F lqbCaseCut ((Q O P M Y class) (d s g k f u h c e i l t set))
			(flat #"(((lpm_names M d s g k f u h /\ lpm_cont P M u c) /\ lpuTo Q O Y (lm_ev e h c)) /\ (lpg_block P i (lpg_rest (Tb1 u1)) l /\ lpg_expr P M e s u1 u2 (Tb1 u1) l)) /\
				lpt_let P t d f (ll_frame i (yb_set (yb_set mz u1 g) u2 k)) (yb_let (ms f) (ll_const lm_nil) (ll_return f (ms f))) -> lpkMeets Q O P M Y t")
			(let ((names (fst (fst (fst 'anl)))) (cont (snd (fst (fst 'anl)))) (runs (snd (fst 'anl))) (next (snd 'anl)))
				(open 'anr
					(list '(v0)
						(open `(Lsyl lpyHasNone (iand ,(down names) ,(down cont)))
							(list '(e1)
								(let ((value `(Lsyl (lqbNilOf ,(after 'xSetS)) anr))
										(to `(Lsyl lpyNamesTo (iand ,(downs 6 names)
											,(tr `(Lsyl (lpyFrameOf ,saved) (iand ,(fst (fst (fst (at 6 2)))) ,(fst (at 6 1)))) `(sylc xPairEq ,refl ,(sym (at 6 3))))))))
									`(!! opsUse w1 (La1i ,(tset '(i . e1))) (!! opsUse y1 (La1i ,(tset '(0 e h . c))) (!! opsUse z1 (La1i ,(tset '(0 . 0)))
										(Lsyl (lpkMeet ,(tset '(0 e h . c))) (iand ,(downs 5 runs)
											(mpbid (Lsyl lpkPairC ,(at 5 4))
												(Lsyl (lqbBefore ,(after 'xSetS) smMsSet ,(tset '(15 0 0 . 0)) (xSetP ,(tset 13) (xSetP xSetS smMsSet))) (iand ,(snd (at 5 1)) (iand
													(La1i (lqbNilCan ,(after 'xSetS)))
													(!! iald v1 (exp (orrd (Lsyl (lqbLost smMsSet) (iand
														(iand (Lsyl lpyNamesCont (Lsyl (lpfNames xSetS xSetS) ,to))
															(sylc xElL (sylc xPairEq ,refl ,(tr value `(sylc xPairEq ,refl ,(sym (at 6 5))))) (La1i (lpnHere smMsSet xSetS))))
														(mpbird (Lsyl lqbCutC ,(at 6 3)) (Lsyl lqbCut (iand ,(downs 6 next) (iand (iand ,(snd (at 6 2)) ,(downs 6 cont)) ,(at 6 4))))))))))))))))))))))))))

		# -- A value for the frame of a `#let`
		(theorem F lqbFrame ((Q O P M class) (d b u k j n e s h v w i t set))
			(flat #"lpg_only P /\ ((lpcLetOf P M u b d j n e s h /\ lpm_cont P M u k) /\ (lpr_value M v w /\ (ll_enters P b (ll_resume d v) i /\ t = ll_run (ll_resume d v) i))) ->
				lpkMeets Q O P M (lm_rt (lm_one w) (pr (lm_kArg lm_end h) (pr (lm_kRest (lm_clo (lm_qArg n lm_qEnd) e mz h)) (pr lm_kCall k)))) t")
			(let* ((held (fst (snd 'anl))) (names (fst (snd (fst held)))))
				`(!! opsUse j1 (La1i ,bound) (Lsyl (lpkMeet ,(tset '(0 e j1 . k))) (iand
					(Lsyl lqbRun (iand (iand (La1i (lpkHere ,(tset '(1 (2 w 0 . 0) (2 (6 . 0) . h) (3 3 ((2 n 0 . 0) . e) 0 . h) (0 . 0) . k))))
						(Lsyl lqbNamesRec ,names)) anr))
					(Lsyl (lqbLet (smSetSet xSetS ,(tset '(0 (3 . 0) . v))) ,(tset 1) ,(tset 2) ,(tset 3) ,(tset 0) xSetS) (iand
						(iand (Lsyl (lpkInRun ,(tset '(5 3 (15 6 1 . 0) . j))) (iand ,(fst 'anl) (iand ,(fst (fst held)) ,(snd (snd (snd 'anl))))))
							(iand (iand (Lsyl lpaNames (iand ,names ,(snd `(Lsyl lpaGoesIn ,(fst (fst held))))))
								(iand (La1i (lpnHere ,(tset 0) ,(tset '((3 . 0) . v)))) ,(fst (snd (snd 'anl))))) anr))
						(iand ,(snd held)
							(mpbird (Lsyl lpoExprC (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand (La1i ,(suc 3)) ,refl)))))) ,(snd (snd (fst held))))))))))))
		(theorem F lqbRt ((Q O P M class) (x e t v w u k set))
			#"(lpg_only P /\ lpcOutLet P M u k) /\ (lpr_value M v w /\ (x = lm_rt (lm_one v) u /\ ll_go Q O P x e t)) -> e = mz /\ lpkMeets Q O P M (lm_rt (lm_one w) k) t"
			(open (snd 'anl)
				(list '(b0 d0 u0 k0 j0 n0 e0 s0 h0)
					(let ((out `(Lsyl lptGoesOut (iand (iand ,(tr (down (fst (snd 'anr))) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(fst (snd 'anr)))))
									,(fst (fst `(Lsyl lpaGoesIn ,(fst (fst (fst 'anr))))))) ,(down (snd (snd 'anr)))))))
						`(iand ,(fst out)
							,(open (snd out)
								(list '(i1)
									`(mpbird (Lsyl lpkMeetsC (Lsyl lpkRtC ,(snd (snd (at 2 1)))))
										(Lsyl lqbFrame (iand ,(downs 2 (fst 'anl)) (iand ,(fst (at 2 1)) (iand ,(downs 2 (fst 'anr)) anr))))))))))))))
