# Bodies that are good in each program that has the blocks written so far, whatever is written later
(define-library (frontend lisp reader proof later)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp push builds) F) frontend/lisp/push/builds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/later"))
		(import-unit F frontend/lisp/push/builds:F)

		(def F lrk_has ((Z L P M class) (dummy x b u set)) wff
			#"A. x (x ec. Z -> x ec. P) /\ A. b A. u (pr b u e. L -> lpr_only M b u)")
		(def F lrk_expr ((Z L E S G K F J class) (dummy p m set)) wff
			#"A. p A. m (lrk_has Z L p m -> lpg_expr p m E S G K F J)")
		(def F lrk_spine ((Z L E S G K F Q J class) (dummy p m set)) wff
			#"A. p A. m (lrk_has Z L p m -> lpg_spine p m E S G K F Q J)")
		(def F lrk_done ((Z L class) (dummy b u n q e s t j set)) wff
			(flat #"A. b A. u (pr b u e. L -> E. n E. q E. e E. s E. t E. j ((u = lpr_lambda n q e s /\ lpg_takes q n t) /\
				(lpg_block Z b lpd_body j /\ lrk_expr Z L e (lpr_args t s) mz u1 u2 j)))"))
		(def F lrk_whole ((Z L P M class) (dummy b u set)) wff
			#"(lpg_only P /\ lrk_has Z L P M) /\ A. b A. u (pr b u e. M -> pr b u e. L)")
		(def F lrk_less ((Z L Y N class) (dummy x b u set)) wff
			#"A. x (x ec. Z -> x ec. Y) /\ A. b A. u (pr b u e. L -> pr b u e. N)")

		# -- In and out of the definitions
		(theorem F lrkExprAt ((Z L E S G K F J class) (bound p m set)) #"lrk_has Z L p m /\ lrk_expr Z L E S G K F J -> lpg_expr p m E S G K F J"
			'(Lmpd anl (Lsyl (!! eal m) (Lsyl (!! eal p) anr))))
		(theorem F lrkSpineAt ((Z L E S G K F Q J class) (bound p m set)) #"lrk_has Z L p m /\ lrk_spine Z L E S G K F Q J -> lpg_spine p m E S G K F Q J"
			'(Lmpd anl (Lsyl (!! eal m) (Lsyl (!! eal p) anr))))
		(theorem F lrkExprOf ((A wff) (Z L E S G K F J class) (bound p m set) (h #"A /\ lrk_has Z L p m -> lpg_expr p m E S G K F J"))
			#"A -> lrk_expr Z L E S G K F J" '(!! iald p (!! iald m (exp h))))
		(theorem F lrkSpineOf ((A wff) (Z L E S G K F Q J class) (bound p m set) (h #"A /\ lrk_has Z L p m -> lpg_spine p m E S G K F Q J"))
			#"A -> lrk_spine Z L E S G K F Q J" '(!! iald p (!! iald m (exp h))))
		(theorem F lrkParts ((Z L P M class) (bound x b u set)) #"lrk_has Z L P M -> A. x (x ec. Z -> x ec. P) /\ A. b A. u (pr b u e. L -> lpr_only M b u)" 'Lid)
		(theorem F lrkIn ((X Z P class) (bound x y set)) #"A. x (x ec. Z -> x ec. P) /\ X e. Z -> X e. P"
			(open '(Lsyl (bi1i (!! df_clel y)) anr)
				(list '(y) `(Lsyl (bi2i (!! df_clel y)) ,(ex '(y) `(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (Lsyl (!! seq_sp x) ,(down 'anl)))))))))
		(theorem F lrkHasBlock ((Z L P M N T J class)) #"lrk_has Z L P M /\ lpg_block Z N T J -> lpg_block P N T J"
			`(iand ,(fst 'anr) (Lsyl (!! lrkIn x1 y1) (iand (Lsyl anl (Lsyl (!! lrkParts x1 b1 u1) anl)) ,(snd 'anr)))))
		(theorem F lrkOnly ((Z L P M class) (bound b u set)) #"lrk_has Z L P M /\ pr b u e. L -> lpr_only M b u"
			`(Lmpd anr (Lsyl (!! eal u) (Lsyl (!! eal b) (Lsyl anr (Lsyl (!! lrkParts x1 b u) anl))))))

		# -- The rules that need a block written elsewhere
		(define (at-block p) `(Lsyl lrkHasBlock (iand anr ,(down p))))
		(define (at-expr p) `(Lsyl (!! lrkExprAt p1 m1) (iand anr ,(down p))))
		(define (at-spine p) `(Lsyl (!! lrkSpineAt p1 m1) (iand anr ,(down p))))
		(theorem F pub lrk_ifFrame ((Z L class) (a b c s g k f n j h m r q set))
			(flat #"(lpg_block Z n (lpg_rest (Tb1 u1)) (lpg_choose mz (Tb1 u1) j h) /\ (r = ms f /\ q = yb_set (yb_set mz u1 g) u2 k)) /\
				(lrk_expr Z L a s g f r m /\ (lrk_expr Z L b s u1 u2 u4 j /\ lrk_expr Z L c s u1 u2 u4 h)) ->
				lrk_expr Z L (lm_if a b c) s g k f (yb_let f (ll_frame n q) m)")
			`(!! lrkExprOf p1 m1 (Lsyl lpbIfFrame (iand (iand ,(at-block (fst 'anl)) ,(down (snd 'anl)))
				(iand ,(at-expr (fst 'anr)) (iand ,(at-expr (fst (snd 'anr))) ,(at-expr (snd (snd 'anr)))))))))
		(theorem F pub lrk_argFrame ((Z L class) (e a s g k f l c j m n q o r set))
			(flat #"((lpg_saves g k l q o r /\ lpg_block Z n (lpg_rest o) j) /\ c = ms f) /\ (lrk_expr Z L e s g f c m /\ lrk_spine Z L a s u1 u2 o (pr r mz) j) ->
				lrk_spine Z L (lm_arg e a) s g k f l (yb_let f (ll_frame n q) m)")
			`(!! lrkSpineOf p1 m1 (Lsyl lpbArgFrame (iand (iand (iand ,(down (fst (fst 'anl))) ,(at-block (snd (fst 'anl)))) ,(down (snd 'anl)))
				(iand ,(at-expr (fst 'anr)) ,(at-spine (snd 'anr)))))))
		# a closure of a lambda whose body may be still to come
		(theorem F lrkOpLambda ((M class) (l q e s g n b o set)) #"lpr_only M b (lpr_lambda n q e s) /\ (o = ll_closure n b g /\ l = lm_lam q e) -> lpg_op M s l g o"
			'(:steps (by decide lpg_op lpr_only (same lpiOnlyC))))
		(theorem F pub lrk_lambda ((Z L class) (l q e s g k f n o set) (bound b u set))
			#"((o = ll_closure n b g /\ l = lm_lam q e) /\ u = lpr_lambda n q e s) /\ pr b u e. L -> lrk_expr Z L l s g k f (yb_let f o (ll_return k f))"
			`(!! lrkExprOf p1 m1 (Lsyl lpbOp (Lsyl lrkOpLambda (iand
				(mpbid (Lsyl lpiOnlyC (iand ,refl (iand ,refl ,(down (snd 'anl))))) (Lsyl (!! lrkOnly b u) (iand anr ,(down 'anr))))
				,(down (fst 'anl)))))))

		# -- More blocks, and the end
		(theorem F lrkLessParts ((Z L Y N class) (bound x b u set))
			#"lrk_less Z L Y N -> A. x (x ec. Z -> x ec. Y) /\ A. b A. u (pr b u e. L -> pr b u e. N)" 'Lid)
		(theorem F lrkLessHas ((Z L Y N P M class)) #"lrk_less Z L Y N /\ lrk_has Y N P M -> lrk_has Z L P M"
			(let ((less '(Lsyl (!! lrkLessParts x1 b1 u1) (Lsyl anl anl))) (has '(Lsyl anr anl)))
				`(iand
					(!! iald x1 (exp (Lmpd (Lmpd anr (Lsyl (!! eal x1) ,(fst less))) (Lsyl (!! eal x1) (Lsyl anl (Lsyl (!! lrkParts x1 b1 u1) ,has))))))
					(!! iald b1 (!! iald u1 (exp (Lsyl (!! lrkOnly b1 u1) (iand ,has (Lmpd anr (Lsyl (!! eal u1) (Lsyl (!! eal b1) ,(snd less))))))))))))
		(theorem F pub lrk_more ((Z L Y N E S G K F J class))
			#"lrk_less Z L Y N /\ lrk_expr Z L E S G K F J -> lrk_expr Y N E S G K F J"
			`(!! lrkExprOf p1 m1 (Lsyl (!! lrkExprAt p1 m1) (iand (Lsyl lrkLessHas (iand ,(down 'anl) anr)) ,(down 'anr)))))
		(theorem F lrkDoneAt ((Z L P M class) (bound b u n q f s t i set))
			(flat #"(lrk_has Z L P M /\ lrk_done Z L) /\ pr b u e. L -> E. n E. q E. f E. s E. t E. i ((u = lpr_lambda n q f s /\ lpg_takes q n t) /\
				(lpg_block Z b lpd_body i /\ lrk_expr Z L f (lpr_args t s) mz u1 u2 i))")
			`(Lmpd anr (Lsyl (!! eal u) (Lsyl (!! eal b) ,(snd 'anl)))))
		(theorem F lrkWholeParts ((Z L P M class) (bound b u set))
			#"lrk_whole Z L P M -> (lpg_only P /\ lrk_has Z L P M) /\ A. b A. u (pr b u e. M -> pr b u e. L)" 'Lid)
		(theorem F lrkWholeHas ((Z L P M class)) #"lrk_whole Z L P M -> lpg_only P /\ lrk_has Z L P M" '(Lsyl anl (!! lrkWholeParts b1 u1)))
		(theorem F lrkNamed ((Z L P M class) (bound b u set)) #"lrk_whole Z L P M /\ pr b u e. M -> pr b u e. L"
			`(Lmpd anr (Lsyl (!! eal u) (Lsyl (!! eal b) (Lsyl anr (Lsyl (!! lrkWholeParts b u) anl))))))
		(theorem F lrkLambdas ((Z L class) (bound b u n q f s t i p m set))
			#"lrk_whole Z L p m /\ lrk_done Z L -> lpg_lambdas p m"
			(let* ((has '(Lsyl anr (Lsyl lrkWholeHas anl))) (there `(Lsyl (!! lrkNamed b u) (iand ,(down 'anl) anr))))
				`(!! iald b (!! iald u (exp
					(iand (Lsyl (!! lrkOnly b u) (iand ,(down has) ,there))
						(Lmpd (Lsyl (!! lrkDoneAt b u n q f s t i) (iand (iand ,(down has) ,(down 'anr)) ,there))
							,(foldr (λ (x p) `(!! eximd ,x ,p))
								`(exp (iand ,(fst 'anr) (iand (Lsyl lrkHasBlock (iand ,(downs 2 has) ,(fst (snd 'anr))))
									(Lsyl (!! lrkExprAt p m) (iand ,(downs 2 has) ,(snd (snd 'anr)))))))
								'(n q f s t i)))))))))
		(theorem F pub lrk_program ((Z L class) (e set) (bound p m j set))
			#"(lrk_whole Z L p m /\ lrk_done Z L) /\ (lpg_block Z mz lpd_body j /\ lrk_expr Z L e mz mz u1 u2 j) -> lpg_program p e"
			(let ((has `(Lsyl anr (Lsyl lrkWholeHas ,(fst 'anl)))))
				`(iand (Lsyl anl (Lsyl lrkWholeHas ,(fst 'anl))) (Lsyl (!! iex m) (iand
					(Lsyl (!! lrkLambdas b1 u1 n1 q1 f1 s1 t1 i1 p m) anl)
					(Lsyl (!! iex j) (iand (Lsyl lrkHasBlock (iand ,has ,(fst 'anr))) (Lsyl (!! lrkExprAt p m) (iand ,has ,(snd 'anr))))))))))))
