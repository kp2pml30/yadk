# Safe runs through the ends of a body that are not jumps: exit and ref_new
(define-library (frontend sx baseline proof new)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof run) state-specs run-sets lifted in-q step-at)
		(prefix (only (frontend sx baseline proof run) F) frontend/sx/baseline/proof/run:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/new"))
		(import-unit F frontend/sx/baseline/proof/run:F)
		(define V 'xSetS)
		(define ES '(xSetP xSetS xSetS))

		# no context has the step, whose bound names are in use
		(theorem F skrNoStep ((P class) (p set) (bound s1 t1 set)) #"pr mz p e. yo_step P -> mz = u1"
			(named `(Lmpd (!! xRelE s1 t1 ,(num 0) ,V) (La1i
				,(foldr (λ (x k) `(!! eex ,x ,k))
					`(imp (Lcom12 ,(foldr (λ (x k) `(!! eex ,x ,k))
						`(exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym ,(fst (fst 'anl))) ,(fst 'anr)))) '(h1 m1 g1 k1 e1 r1))))
					'(s1 t1))))))
		(theorem F skrEnd ((I T P R class) (d set) (bound p s1 t1 set)) #"skr_safe I T (yo_step P) R mz d"
			`(!! skr_end p ,V (!! nexi p (mt (!! skrNoStep s1 t1) ,(ne 0 1)))))
		(define exit-event `(xSetP ,(num 60) ,V))
		(define code-type `(xSetP ,(num 0) ,(num 64)))
		(theorem F skrExitSet ((Q wff) (I T P R class) (h m g c b w set) (bound p e c2 d t k w2 set)
				(at #"Q -> skv_is g c (pr (yb_bv u40) w)") (ev #"Q -> pr b (pr (linux_amd64_exitEvent w) mz) e. T"))
			#"Q -> skr_safe I T (yo_step P) R (yo_state h m g (linux_amd64_exit c)) b"
			`(Lsyl (skr_step ,(pS V V V (num 4) (num 3) V) ,V) (Lsyl (bi2i (!! skrNextAt p e c2 d)) (iand
				,(put-as 'p `(xSetP ,exit-event ,(num 0))
					`(mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl (obp_exit ,V ,V ,V ,V ,V) (Lsyl skv_val (Lsyl at anl)))))
				(!! iald e @ !! iald c2 @ exp ,(wits `((k ,(pS (num 4) (num 3) V)) (t ,ES))
					(uses '(w2) `(sylc (!! obp_exitE w2) anlr
							,(renamed '((k . anlr) (t . anr)) (λ (lf rl eq) (rl '(wcel (pr (yo_state h m g k) t) (yo_step P)) (at 3 1)))))
						(note `(xInjD ,V ,V ,exit-event ,(num 0) (mEqTrd (opsSym ,(at 4 3)) ,(snd 'anr)))
							(note (snd `(Lsyl (skvTyped ,code-type ,V ,code-type ,V) (iand (Lsyl at ,(up 5)) ,(fst (at 2 1)))))
								`(orrd ,(put-as 'd (num 0)
									`(iand
										(mpbird (Lsyl skrElL (Lsyl xEq2 (sylc xPairEq (mEqTrd ,(fst (at 3 1)) (Lsyl xEq2 ,(at 3 2))) anr))) (Lsyl ev ,(up 7)))
										(Lmpd (La1i (!! skrEnd p2 s1 t1)) (Lsyl skr_safeEq (iand (opsSym ,(snd (at 3 1))) ,refl)))))))))))))))
		(theorem F pub skr_exit ((Q wff) (I T P R H M G B C W class) (hC #"xSet C") (hW #"xSet W")
				(at #"Q -> skv_is G C (pr (yb_bv u40) W)") (ev #"Q -> pr B (pr (linux_amd64_exitEvent W) mz) e. T"))
			#"Q -> skr_run I T P R H M G (linux_amd64_exit C) B"
			(lifted '((c (La1i hC)) (w (La1i hW))) '(linux_amd64_exit c)
				(λ (d lf rl safe)
					`(!! skrExitSet p e c2 dd t k w2 ,(rl '(skv_is g c (pr (yb_bv u40) w)) (in-q d 'at))
						,(rl '(wcel (pr b (pr (linux_amd64_exitEvent w) mz)) T) (in-q d 'ev))))))

		# What a step of ref_new gives, for given targets
		(define (new-end x y a w k l)
			(string-append "(E. o E. i (yo_makes h " x " " y " o i /\\ t = yo_state i m (yo_newArgs g " a " o) " k ") \\/ ~ (" x " = mz /\\ " y " = mz) /\\ t = yo_state h m (yb_args g " w ") " l ")"))
		(theorem F skrNewEndC ((h m g t x y a w k l x2 y2 a2 w2 k2 l2 set) (bound o i set))
			(string-append "((x2 = x /\\ y2 = y) /\\ (a2 = a /\\ w2 = w)) /\\ (k2 = k /\\ l2 = l) -> (" (new-end "x2" "y2" "a2" "w2" "k2" "l2") " <-> " (new-end "x" "y" "a" "w" "k" "l") ")")
			(proof (by congr)))
		(theorem F skrAnBi ((X D C E wff) (h #"C /\ X -> (D <-> E)")) #"X /\ D -> C -> E"
			'(exp (mpbid (Lsyl h (iand anr anll)) anlr)))
		(theorem F skrEnterTo ((P N G J S class)) #"yb_types G = S -> (yo_enters P N G J <-> pr N (pr S J) e. P)" '(Lsyl skrElL (Lsyl xEq2 xEq1)))
		(define (entered at ty p) (snd `(Lsyl (skvTyped ,V ,V ,V ,V) (iand ,at (mpbid (Lsyl skrEnterTo ,ty) ,p)))))
		(theorem F skrNewInv ((P class) (h m g r q u a f w x y s j s2 l t set) (bound o i r9 q9 u9 a9 f9 w9 x9 y9 k9 l9 set))
			(string-append "(skv_is g r (pr (yb_bv u40) x) /\\ skv_is g q (pr (yb_bv u40) y)) /\\ ((yb_types (yo_newArgs g a mz) = s /\\ skv_is P u (pr s j)) /\\ (yb_types (yb_args g w) = s2 /\\ skv_is P f (pr s2 l))) -> yo_newStep P h m g (yo_new r q u a f w) t -> "
				(new-end "x" "y" "a" "w" "j" "l"))
			(let* ((inj (λ (a b e) `(xInjD ,a ,b ,a ,b ,e)))
					(q-set (pS V ES V V)) (r-set `(xSetP ,V ,q-set))
					(is (pth 'anr 'anl 'anl)) (in1 (pth 'anr 'anl 'anr)) (in2 (pth 'anr 'anr))
					(e1 (snd (inj (num 12) r-set (fst is)))) (e2 (snd (inj V q-set e1))) (e3 (snd (inj V `(xSetP ,ES ,ES) e2)))
					(ua (inj V V (fst (inj ES ES e3)))) (fw (inj V V (snd (inj ES ES e3))))
					(given
						(map (λ (g) (cons (car g) `(opsSym ,(cdr g))))
							`((r9 . ,(fst (inj V q-set e1))) (q9 . ,(fst (inj V `(xSetP ,ES ,ES) e2)))
								(u9 . ,(fst ua)) (a9 . ,(snd ua)) (f9 . ,(fst fw)) (w9 . ,(snd fw)))))
					(count (λ (known p) (snd `(Lsyl (skvTyped ,code-type ,V ,code-type ,V) (iand ,known ,p))))))
				(named `(Lcom12 ,(foldr (λ (x k) `(!! eex ,x ,k))
					`(skrAnBi (Lsyl skrNewEndC ,(renamed given (λ (lf rl eq)
						`(iand
							(iand
								(iand ,(count (pth 'anl 'anl 'anl) (lf '(yb_at g r9 (yb_bv u40) x9) (pth is 'anr 'anl)))
									,(count (pth 'anl 'anl 'anr) (lf '(yb_at g q9 (yb_bv u40) y9) (pth is 'anr 'anr))))
								(iand ,(cdr (assq 'a9 given)) ,(cdr (assq 'w9 given))))
							(iand ,(entered (pth 'anl 'anr 'anl 'anr) (pth 'anl 'anr 'anl 'anl) (lf '(yo_enters P u9 (yo_newArgs g a9 mz) k9) (snd in1)))
								,(entered (pth 'anl 'anr 'anr 'anr) (pth 'anl 'anr 'anr 'anl) (lf '(yo_enters P f9 (yb_args g w9) l9) (snd in2)))))))))
					'(r9 q9 u9 a9 f9 w9 x9 y9 k9 l9))))))
		(theorem F skrNewArgsSet ((g a set) (O class) (hO #"xSet O")) #"xSet (yo_newArgs g a O)"
			`(ax_mp (iani abp_sjSetArgs (iani ,(num 1) (xSetP (xSetP ,(num 2) ,(num 0)) (xSetP ,(num 1) hO)))) skvSetSet))
		(theorem F skrNewC ((P n class) (h m g k t set)) #"k = n -> (yo_newStep P h m g k t <-> yo_newStep P h m g n t)" (proof (by congr)))
		(theorem F skrMakesNone ((H X Y class)) #"X = mz /\ Y = mz -> yo_makes H X Y mz H"
			(with-dummies (z) `(orld (iand Lid (iand ,refl ,refl)))))
		(define new-set (pS (num 12) V V ES V V))
		(theorem F skrNewSet ((Q wff) (I T P R class) (h m g r q u a f w x y s j s2 l b set) (bound o i p e c d t k n set)
				(cnt #"Q -> skv_is g r (pr (yb_bv u40) x) /\ skv_is g q (pr (yb_bv u40) y)")
				(ok #"Q -> yb_argsOk g a /\ ~ E. o pr u1 o e. a") (ty #"Q -> yb_types (yo_newArgs g a mz) = s") (at #"Q -> skv_is P u (pr s j)")
				(ok2 #"Q -> yb_argsOk g w") (ty2 #"Q -> yb_types (yb_args g w) = s2") (at2 #"Q -> skv_is P f (pr s2 l)")
				(go #"Q /\ yo_makes h x y o i -> skr_safe I T (yo_step P) R (yo_state i m (yo_newArgs g a o) j) b")
				(no #"Q /\ ~ (x = mz /\ y = mz) -> skr_safe I T (yo_step P) R (yo_state h m (yb_args g w) l) b"))
			#"Q -> skr_safe I T (yo_step P) R (yo_state h m g (yo_new r q u a f w)) b"
			(let* ((targets
						`(iand (iand (Lsyl skv_val ,(fst 'cnt)) (Lsyl skv_val ,(snd 'cnt)))
							(iand (iand ok (mpbird (Lsyl skrEnterTo ty) (Lsyl skv_val at))) (iand ok2 (mpbird (Lsyl skrEnterTo ty2) (Lsyl skv_val at2))))))
					(goes (λ (next step)
						(put-as 'p `(xSetP ,(num 0) ,next) `(mpbird (Lsyl skrElL (Lsyl xEq2 anr)) (Lsyl ,step anl)))))
					(vs (λ (n) (map (λ (_) V) (iota 0 1 n))))
					# the next state c is the one of a case, where the run is safe
					(safe (λ (is c go) `(orld (iand ,(fst c) (Lmpd ,go (Lsyl skr_safeEq (iand (opsSym (mEqTrd ,(snd c) ,is)) ,refl))))))))
				`(Lsyl (skr_step ,(pS V V V new-set) ,V) (Lsyl (bi2i (!! skrNextAt p e c d)) (iand
					(Lmpd (La1i em) (eord
						(exp ,(goes (pS V V `(skrNewArgsSet ,(num 0)) V)
							`(Lsyl (!! obp_new o ,@(vs 13),(num 0) ,V (skrNewArgsSet ,(num 0)))
								(iand (Lsyl ,targets anl) (Lsyl skrMakesNone anr)))))
						(exp ,(goes (pS V V 'abp_sjSetArgs V)
							`(Lsyl (!! obp_newFail o ,@(vs 13)abp_sjSetArgs) (iand (Lsyl ,targets anl) anr))))))
					(!! iald e @ !! iald c @ exp ,(wits `((k ,new-set) (t ,ES))
						(uses '(n) `(sylc (!! obp_newE n) anlr
								,(renamed '((k . anlr) (t . anr)) (λ (lf rl eq) (rl '(wcel (pr (yo_state h m g k) t) (yo_step P)) (at 3 1)))))
							(note `(xInjD ,V ,V ,(num 0) ,V (mEqTrd (opsSym ,(at 4 3)) ,(fst 'anr)))
								(let ((q (up 5)))
									(el2 `(sylc (!! skrNewInv o i r9 q9 u9 a9 f9 w9 x9 y9 k9 l9)
											(Lsyl (iand cnt (iand (iand ty at) (iand ty2 at2))) ,q)
											(mpbid (Lsyl skrNewC ,(at 5 2)) ,(snd (at 2 1))))
										(case-ex '(o i) (safe (snd 'anr) 'anlr `(Lsyl go (iand ,(up 6) ,(fst 'anr)))))
										`(exp ,(safe (snd 'anr) 'anlr `(Lsyl no (iand ,(up 6) ,(fst 'anr))))))))))))))))
		(theorem F skrNewArgsC ((G A O class) (bound g a set) (hA #"xSet A") (hO #"xSet O")) #"xSet G -> xSet (yo_newArgs G A O)"
			`(!! opsUse g Lid (!! opsUse a (La1i hA) (sylc abp_sjSetEq
				(Lsyl congr_yo_newArgs (iand anlr (iand anr ,refl))) (La1i (skrNewArgsSet hO))))))
		(theorem F pub skr_new ((Q wff) (I T P R H M G B C D U A F W X Y S J S2 L class) (bound o i set) (hC #"xSet C") (hD #"xSet D")
				(hU #"xSet U") (hA #"xSet A") (hF #"xSet F") (hW #"xSet W") (hX #"xSet X") (hY #"xSet Y") (hS #"xSet S") (hJ #"xSet J")
				(hS2 #"xSet S2") (hL #"xSet L") (cnt #"Q -> skv_is G C (pr (yb_bv u40) X) /\ skv_is G D (pr (yb_bv u40) Y)")
				(ok #"Q -> yb_argsOk G A /\ ~ E. o pr u1 o e. A") (ty #"Q -> yb_types (yo_newArgs G A mz) = S") (at #"Q -> skv_is P U (pr S J)")
				(ok2 #"Q -> yb_argsOk G W") (ty2 #"Q -> yb_types (yb_args G W) = S2") (at2 #"Q -> skv_is P F (pr S2 L)")
				(go #"Q /\ yo_makes H X Y o i -> skr_run I T P R i M (yo_newArgs G A o) J B")
				(no #"Q /\ ~ (X = mz /\ Y = mz) -> skr_run I T P R H M (yb_args G W) L B"))
			#"Q -> skr_run I T P R H M G (yo_new C D U A F W) B"
			(let* ((specs (zip (λ (x h) (list x `(La1i ,h))) '(r q u a f w x y s j s2 l) '(hC hD hU hA hF hW hX hY hS hJ hS2 hL)))
					(names (append state-specs specs)))
				(lifted specs '(yo_new r q u a f w)
					(λ (d lf rl safe)
						(let* ((in (λ (t p) (rl t (in-q d p))))
								(sets (run-sets (+ d 1)))
								# a run in a case T, whose store and environment are sets by H and G
								(case (λ (t state go h g)
									(renamed (sets-given names 1) (λ (lf rl eq)
										(rl `(skr_safe I T (yo_step P) R ,state b)
											`(Lmpd (iand (iand ,h ,(cadr sets)) (iand ,g ,(cadddr sets)))
												(Lsyl ,go (iand ,(fst (up (+ d 1))) ,(lf t 'anr))))))))))
							`(!! skrNewSet o i p e c dd t k n
								,(in '(and (skv_is g r (pr (yb_bv u40) x)) (skv_is g q (pr (yb_bv u40) y))) 'cnt)
								(iand ,(in '(yb_argsOk g a) (fst 'ok))
									(mpbird (noteqd (!! exeqd o (Lsyl skvElR,(cdr (assq 'a (sets-given names 0)))))) ,(in-q d (snd 'ok))))
								,(in '(= (yb_types (yo_newArgs g a mz)) s) 'ty) ,(in '(skv_is P u (pr s j)) 'at)
								,(in '(yb_argsOk g w) 'ok2) ,(in '(= (yb_types (yb_args g w)) s2) 'ty2) ,(in '(skv_is P f (pr s2 l)) 'at2)
								,(case '(yo_makes h x y o i) '(yo_state i m (yo_newArgs g a o) j) 'go `(La1i ,V)
									`(Lsyl (!! skrNewArgsC g0 a0 hA ,V) ,(list-ref sets 2)))
								,(case '(not (and (= x mz) (= y mz))) '(yo_state h m (yb_args g w) l) 'no (car sets)
									`(Lsyl (!! skrArgsSet g0 a0) (iand (iand ,(list-ref sets 2) (La1i hW)) ,refl)))))))))
))
