# A value that goes to a continuation: the block behind the frame does what the meaning does then
(define-library (frontend lisp push rets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) inst the tset)
		(prefix (only (model yair link env) F) model/yair/link/env:)
		(prefix (only (frontend lisp push conts) F) frontend/lisp/push/conts:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/rets"))
		(import-unit F frontend/lisp/push/conts:F)
		(import-unit F model/yair/link/env:F)
		# -- A block has 1 body
		(theorem F lpaOnlyC ((P class) (a b set) (x y z w class)) #"a = b /\ (x = z /\ y = w) -> ((pr a x e. P /\ pr a y e. P -> x = y) <-> (pr b z e. P /\ pr b w e. P -> z = w))"
			(proof (by congr)))
		(theorem F lpaBodySets ((P class) (b t j k set)) #"lpg_only P -> pr b (pr t j) e. P /\ pr b (pr t k) e. P -> j = k"
			`(exp ,(snd `(xInjD xSetS xSetS xSetS xSetS (imp
				,(inst '(b1 x1 y1) '(b (t . j) (t . k)) 'Lid (λ (p) `(mpbid (Lsyl lpaOnlyC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,p))))))))
		(theorem F lpaTypesEq ((G H class)) #"G = H -> yb_types G = yb_types H" (proof (by congr)))
		(theorem F lpaTypesIs ((G class) (g set)) #"g = G -> xSet (yb_types G)"
			'(!! opsUse t (La1i yl_typesSet) (Lsyl (!! iex t) (mEqTrd anr (Lsyl lpaTypesEq anl)))))
		(theorem F lpaTypesSet ((G class)) #"xSet G -> xSet (yb_types G)" '(!! eex g1 lpaTypesIs))
		(theorem F lpaTypesC ((D T class) (v w set)) #"v = w -> (yb_types (ll_resume D v) = T /\ xSet (ll_resume D v) <-> yb_types (ll_resume D w) = T /\ xSet (ll_resume D w))"
			(proof (by congr)))
		(theorem F lpaGoesTypes ((P B D F J class) (v set)) #"lpm_goesOn P B D F J -> yb_types (ll_resume D v) = lpg_rest F /\ xSet (ll_resume D v)"
			(inst '(v1) '(v) 'anr (λ (p) `(mpbid (Lsyl lpaTypesC anr) ,p))))
		(theorem F lpaGoesIn ((P B D F J class)) #"lpm_goesOn P B D F J -> lpg_block P B (lpg_rest F) J /\ (lpm_new D mz /\ paLT mz F)" (with-dummies (d1) 'anl))
		(theorem F lpaBody ((P D F J class) (b v j set) (hj #"xSet J"))
			#"lpg_only P /\ (lpm_goesOn P b D F J /\ ll_enters P b (ll_resume D v) j) -> j = J"
			(let ((types `(Lsyl lpaGoesTypes ,(fst 'anr)))
					(body (λ (t j p) `(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,t ,j)) ,p))))
				`(!! opsUse t1 (Lsyl lpaTypesSet ,(snd types)) (!! opsUse j1 (La1i hj)
					,(tr
						`(Lmpd (iand ,(body (sym (at 2 1)) refl (snd (snd (snd (up 2)))))
								,(body (tr (sym (fst (downs 2 types))) (sym (at 2 1))) (sym (at 2 2)) (snd (fst `(Lsyl lpaGoesIn ,(fst (snd (up 2))))))))
							(Lsyl lpaBodySets ,(fst (up 2))))
						'anr)))))

		# -- The names of the body behind a frame
		(theorem F lpaNames ((M D V f class) (s u h set)) #"lpm_names M D s u1 u2 f u h /\ (lpm_new D mz /\ paLT mz f) -> lpm_names M (yb_set D mz V) s u1 u2 f u h"
			(with-dummies (d1 d2 d3)
				`(iand (iand
						(Lsyl (lpfEnvStays ,(tset 1)) (iand ,(fst 'anr) ,(fst (fst 'anl))))
						(Lsyl (lpnStays ,(tset 2) ,(tset '((5 . 0) . x))) (iand ,(fst 'anr) ,(snd (fst 'anl)))))
					(Lsyl lpnFreshFirst (iand ,(snd 'anl) ,(snd 'anr))))))
		(define contents '(lpm_names lpm_cont lpm_waits lpg_spine lpg_expr (same lpcNamesC lpcContC lpcWaitsC lpcSpineC lpoExprC)))
		(theorem F lpaDoesSpine ((P M D J class) (s f u h k l c e t set))
			#"(lpm_names M D s u1 u2 f u h /\ lpm_cont P M u k) /\ ((lpm_waits M D l k c /\ lpg_spine P M e s u1 u2 f l J) /\ t = lm_ev e h c) -> lpm_does P M D J t"
			`(:steps (by decide ,@contents)))
		(theorem F lpaDoesExpr ((P M D J t class) (s u h k e set))
			#"(lpm_names M D s u1 u2 u4 u h /\ lpm_cont P M u k) /\ (lpg_expr P M e s u1 u2 u4 J /\ t = lm_ev e h k) -> lpm_does P M D J t"
			`(:steps (by decide ,@contents)))
		(theorem F lpaDoesC ((P M D E J K S T class)) #"D = E /\ (J = K /\ S = T) -> (lpm_does P M D J S <-> lpm_does P M E K T)" (proof (by congr)))

		# -- The rest of a spine: the value waits too
		(define value (λ (n) (tset `(,n (3 . 0) . v))))
		(theorem F lpaWaits ((M D class) (l k c v w set))
			#"(lpm_waits M D l k c /\ lpm_new D mz) /\ lpr_value M v w -> lpm_waits M (ll_resume D v) (pr l mz) k (pr (lm_kRest w) c)"
			`(!! opsUse z1 (La1i ,(tset 0))
				(mpbid (Lsyl lpcWaitsC (iand ,refl (iand (sylc xPairEq ,refl anr) (iand ,refl ,refl))))
					(Lsyl lpwIn (iand (iand
							(sylc xElL (sylc xPairEq ,(sym 'anr) ,refl) (La1i (lpnHere ,(tset 0) ,(tset '((3 . 0) . v)))))
							,(snd (up 1)))
						(Lsyl lpwGrow ,(fst (up 1))))))))
		(theorem F lpaArg ((P M D class) (b u k f j e s h l c v w set))
			#"((lpm_goesOn P b D f j /\ ((lpm_names M D s u1 u2 f u h /\ lpm_waits M D l k c) /\ lpg_spine P M e s u1 u2 f (pr l mz) j)) /\ lpm_cont P M u k) /\ lpr_value M v w -> lpm_does P M (ll_resume D v) j (lm_ev e h (pr (lm_kRest w) c))"
			(let* ((held '(Lsyl anl anl)) (in (snd `(Lsyl lpaGoesIn ,(fst held)))) (names (fst (fst (snd held)))) (waits (snd (fst (snd held)))))
				`(!! opsUse l1 (La1i (xSetP xSetS ,(tset 0))) (!! opsUse c1 (La1i ,(tset '((3 . w) . c)))
					(!! opsUse t1 (La1i (xSetP ,(tset 0) (xSetP xSetS (xSetP xSetS xSetS))))
						(mpbid (Lsyl lpaDoesC (iand ,refl (iand ,refl ,(tr 'anr `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(at 2 1))))))))
							(Lsyl lpaDoesSpine (iand
								(iand (Lsyl lpaNames (iand ,(downs 3 names) ,(downs 3 in))) ,(snd (fst (up 3))))
								(iand (iand
										(mpbird (Lsyl lpcWaitsC (iand ,refl (iand ,(at 3 1) (iand ,refl ,(at 3 2)))))
											(Lsyl lpaWaits (iand (iand ,(downs 3 waits) ,(fst (downs 3 in))) ,(snd (up 3)))))
										(mpbird (Lsyl lpcSpineC (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,(at 3 1) ,refl)))))))
											,(downs 3 (snd (snd held)))))
									anr)))))))))

		# -- The 2nd of a `#seq`: the value is lost
		(theorem F lpaDoesNext ((P M D J t class) (s u h k e set))
			#"(lpm_names M D s u1 u2 (Tb1 u1) u h /\ lpm_cont P M u k) /\ (lpg_expr P M e s u1 u2 (Tb1 u1) J /\ t = lm_ev e h k) -> lpm_does P M D J t"
			`(:steps (by decide ,@contents)))
		(theorem F lpaSeq ((P M D t class) (b u k j e s h v set))
			#"((lpm_goesOn P b D (Tb1 u1) j /\ (lpm_names M D s u1 u2 (Tb1 u1) u h /\ lpg_expr P M e s u1 u2 (Tb1 u1) j)) /\ lpm_cont P M u k) /\ t = lm_ev e h k -> lpm_does P M (ll_resume D v) j t"
			(let* ((held '(Lsyl anl anl)) (in (snd `(Lsyl lpaGoesIn ,(fst held)))))
				`(Lsyl lpaDoesNext (iand (iand (Lsyl lpaNames (iand ,(fst (snd held)) ,in)) ,(snd 'anl)) (iand ,(snd (snd held)) anr)))))

		# -- An arm of an `if`: 3 is the bit
		(theorem F lpaMore ((M D V class) (s u h set)) #"lpm_names M D s u1 u2 (Tb1 u1) u h -> lpm_names M (yb_set D (Tb1 u1) V) s u1 u2 u4 u h"
			`(mpbid (Lsyl lpcNamesC (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand (La1i ,(suc 3)) (iand ,refl ,refl)))))))
				(lpfNames ,(tset 1) ,(tset 2))))
		(theorem F lpaIf ((P M D t class) (b u k j m a e s h v z set))
			#"((lpm_goesOn P b D (Tb1 u1) (lpg_choose mz (Tb1 u1) j m) /\ (lpm_names M D s u1 u2 (Tb1 u1) u h /\ (lpg_expr P M a s u1 u2 u4 j /\ lpg_expr P M e s u1 u2 u4 m))) /\ lpm_cont P M u k) /\ (v = lm_false /\ t = lm_ev e h k \/ ~ v = lm_false /\ t = lm_ev a h k) -> lpm_chosen P M (yb_set (ll_resume D v) (Tb1 u1) (pr (yb_bv u1) z)) v j m t"
			(let* ((held '(Lsyl anl anl)) (in (snd `(Lsyl lpaGoesIn ,(fst held))))
					(does (λ (expr)
							`(Lsyl lpaDoesExpr (iand (iand ,(down `(Lsyl lpaMore (Lsyl lpaNames (iand ,(fst (snd held)) ,in)))) ,(down (snd 'anl)))
								(iand ,(down expr) ,(snd 'anr)))))))
				(cases* 'anr
					`(orld (iand ,(fst 'anr) ,(does (snd (snd (snd held))))))
					`(orrd (iand ,(fst 'anr) ,(does (fst (snd (snd held)))))))))))
