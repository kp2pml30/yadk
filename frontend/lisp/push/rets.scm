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
		(theorem F lpaGoesIn ((P B D F J class)) #"lpm_goesOn P B D F J -> pr B (pr (lpg_rest F) J) e. P /\ (lpm_new D mz /\ paLT mz F)" (with-dummies (d1) 'anl))
		(theorem F lpaBody ((P D F J class) (b v j set) (hj #"xSet J"))
			#"lpg_only P /\ (lpm_goesOn P b D F J /\ ll_enters P b (ll_resume D v) j) -> j = J"
			(let ((types `(Lsyl lpaGoesTypes ,(fst 'anr)))
					(body (λ (t j p) `(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,t ,j)) ,p))))
				`(!! opsUse t1 (Lsyl lpaTypesSet ,(snd types)) (!! opsUse j1 (La1i hj)
					,(tr
						`(Lmpd (iand ,(body (sym (at 2 1)) refl (snd (snd (up 2))))
								,(body (tr (sym (fst (downs 2 types))) (sym (at 2 1))) (sym (at 2 2)) (fst `(Lsyl lpaGoesIn ,(fst (snd (up 2)))))))
							(Lsyl lpaBodySets ,(fst (up 2))))
						'anr)))))

		# -- The names of the body behind a frame
		(theorem F lpaNames ((M D V class) (s f u h set)) #"lpm_names M D s u1 u2 f u h /\ (lpm_new D mz /\ paLT mz f) -> lpm_names M (yb_set D mz V) s u1 u2 f u h"
			(with-dummies (d1 d2 d3)
				`(iand (iand
						(Lsyl (lpfEnvStays ,(tset 1)) (iand ,(fst 'anr) ,(fst (fst 'anl))))
						(Lsyl (lpnStays ,(tset 2) ,(tset '((5 . 0) . x))) (iand ,(fst 'anr) ,(snd (fst 'anl)))))
					(Lsyl lpnFreshFirst (iand ,(snd 'anl) ,(snd 'anr))))))
		(define contents '(lpm_names lpm_cont lpm_waits lpg_spine lpg_expr (same lpcNamesC lpcContC lpcWaitsC lpcSpineC lpoExprC)))
		(theorem F lpaDoesSpine ((P M D J class) (s f u h k l c e t set))
			#"(lpm_names M D s u1 u2 f u h /\ lpm_cont P M u k) /\ ((lpm_waits M D l k c /\ lpg_spine P M e s u1 u2 f l J) /\ t = lm_ev e h c) -> lpm_does P M D J t"
			`(:steps (by decide ,@contents)))
		(theorem F lpaDoesExpr ((P M D J class) (s f u h k e t set))
			#"(lpm_names M D s u1 u2 f u h /\ lpm_cont P M u k) /\ (lpg_expr P M e s u1 u2 f J /\ t = lm_ev e h k) -> lpm_does P M D J t"
			`(:steps (by decide ,@contents)))))
