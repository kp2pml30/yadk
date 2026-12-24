# The bodies of the lambdas, from their entry on
(define-library (frontend lisp lower proof bodied)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp lower proof fronts) F) frontend/lisp/lower/proof/fronts:)
		(prefix (only (frontend lisp lower proof applied) F) frontend/lisp/lower/proof/applied:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/bodied"))
		(import-unit F frontend/lisp/lower/proof/fronts:F)
		(import-unit F frontend/lisp/lower/proof/applied:F)
		(define V 'xSetS)
		(define FRAME (tset '(2 (0 . c) . h)))

		# -- The program
		(define only-text #"A. g A. c A. i (ll_enters W B (ll_entry g c) i -> i = K)")
		(def F local lzOnlyBody ((W B K class) (dummy g c i set)) wff only-text)
		(define (codes only) (flat (str #"A. b A. q (pr (lz_ofBody b) q e. C -> E. s E. j E. k (
			(lz_allAny s u2 /\ lz_runs U I T P (lz_sim U P Y C L) Y C L u2 s k j) /\
			(skv_is P q (pr lz_types3 (yb_let u4 (yo_toAny u1) j)) /\ " only ")))")))
		(def F lz_bodyCodes ((U I T P Y C L W class) (dummy b q s j k g c i set)) wff (codes #"A. g A. c A. i (ll_enters W b (ll_entry g c) i -> i = k)"))
		(theorem F lzBodyCodesE ((U I T P Y C L W class) (bound b q s j k set)) (str "lz_bodyCodes U I T P Y C L W -> " (codes "lzOnlyBody W b k")) 'Lid)
		(theorem F lzOnlyBodyOf ((W B K class) (bound g c i set)) #"lzOnlyBody W B K -> ll_enters W B (ll_entry g c) i -> i = K" (all-of '(g c i) 'Lid))
		(theorem F lzEntersSame ((W B G D E class) (i j c set)) #"G = D /\ (c = E /\ j = i) -> (ll_enters W B (ll_entry G c) j <-> ll_enters W B (ll_entry D E) i)" (proof (by congr)))
		(theorem F lzOnlyBodyAt ((W B K G class) (c i set) (hG #"xSet G")) #"lzOnlyBody W B K /\ ll_enters W B (ll_entry G c) i -> i = K"
			(wits `((g1 hG) (c1 ,V) (i1 ,V))
				`(mEqTrd (opsSym ,(at 3 3))
					(Lmpd (mpbird (Lsyl lzEntersSame (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(snd (up 3))) (Lsyl (!! lzOnlyBodyOf g1 c1 i1) ,(fst (up 3)))))))

		# -- The entry
		(define entry "(ll_entry (lm_pair (ll_args c) h) k)")
		(define goes-text
			(str "A. x A. y A. c A. h A. i A. u A. z A. w A. k ((ll_enters W B " entry #" i /\ (lz_world U Y C L x u z /\ (lz_env Y C x y (lm_pair (ll_args c) h) /\ lz_cont Y C x w k))) -> "
				"lz_goes U I T P Y C L x u (lz_anys3 w z y) J (ll_run " entry " i))"))
		(def F local lzBodyGoes ((U I T P Y C L W J B class) (dummy x y c h i u z w k set)) wff goes-text)
		(theorem F lzBodyGoesI ((U I T P Y C L W J B class) (bound x y c h i u z w k set)) (str goes-text " -> lzBodyGoes U I T P Y C L W J B") 'Lid)
		(theorem F lzBodyGoesC ((U I T P Y C L W J K B class) (q set))
			#"J = K -> (skv_is P q (pr lz_types3 J) /\ lzBodyGoes U I T P Y C L W J B <-> skv_is P q (pr lz_types3 K) /\ lzBodyGoes U I T P Y C L W K B)" (proof (by congr)))
		(theorem F lzBodiesI ((U I T P Y C L W class) (bound b q j set))
			#"A. b A. q (pr (lz_ofBody b) q e. C -> E. j (skv_is P q (pr lz_types3 j) /\ lzBodyGoes U I T P Y C L W j b)) -> lz_bodies U I T P Y C L W" 'Lid)
		(theorem F lzBodyEntry ((U I T P Y C L W S K class) (j b set) (bound x y c h i u z w k g set))
			#"(lz_allAny S u2 /\ lz_runs U I T P (lz_sim U P Y C L) Y C L u2 S K j) /\ lzOnlyBody W b K -> lzBodyGoes U I T P Y C L W (yb_let u4 (yo_toAny u1) j) b"
			`(Lsyl (!! lzBodyGoesI x y c h i u z w k) ,(foldr (λ (x p) `(!! iald ,x ,p))
				`(exp (!! iald g (mpbird (Lsyl lzRunC (Lsyl lzMidC (Lsyl lzRunOfC (Lsyl (lzOnlyBodyAt ,FRAME) (iand ,(snd 'anl) ,(fst 'anr))))))
					(Lsyl (!! lz_bodyStarts g ,V ,V ,V ,V ,V ,FRAME ,V ,V) (iand ,(fst 'anl) ,(snd 'anr))))))
				'(x y c h i u z w k))))
		(theorem F lzBodiesOf ((U I T P Y C L W class) (bound b q s1 j k1 j1 x y c h i u z w k g set)) #"lz_bodyCodes U I T P Y C L W -> lz_bodies U I T P Y C L W"
			`(Lsyl (!! lzBodiesI b q j1) (!! iald b (!! iald q (exp
				,(uses '(s1 j k1) `(Lmpd anr ,(all-of '(b q) '(Lsyl (!! lzBodyCodesE b q s1 j k1) anl)))
					(put-as 'j1 (pS (num 5) (num 4) (pS (num 10) (num 0) (num 1)) V)
						`(mpbird (Lsyl lzBodyGoesC anr) (iand ,(fst (snd (at 2 1)))
							(Lsyl (!! lzBodyEntry x y c h i u z w k g) (iand ,(fst (at 2 1)) ,(snd (snd (at 2 1))))))))))))))
		(theorem F pub lz_bodiesOf ((U I T P Y C L W class)) #"lz_bodyCodes U I T P Y C L W -> lz_bodies U I T P Y C L W"
			'(!! lzBodiesOf b q s1 j k1 j1 x y c h i u z w k g))))
