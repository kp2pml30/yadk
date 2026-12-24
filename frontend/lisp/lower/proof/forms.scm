# What the step of a body of the dialect tells, for each form
(define-library (frontend lisp lower proof forms)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp dialect drop) F) frontend/lisp/dialect/drop:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/forms"))
		(import-unit F frontend/lisp/dialect/drop:F)
		(def F lz_varTo ((T D N G I J K class) (dummy y v set)) wff
			#"E. y E. v ((yb_at D G ll_env y /\ ll_look y I J v) /\ T = ll_run (yb_set D N (pr ll_value v)) K)")
		(def F lz_falseTo ((T D N X K class) (dummy v z set)) wff
			(flat #"E. v E. z ((yb_at D X ll_value v /\ (v = lm_false /\ z = u1 \/ ~ v = lm_false /\ z = mz)) /\
				T = ll_run (yb_set D N (pr (yb_bv u1) z)) K)"))
		(def F lz_branchTo ((T D C J K class)) wff #"yb_at D C (yb_bv u1) u1 /\ T = ll_run D J \/ yb_at D C (yb_bv u1) mz /\ T = ll_run D K")
		(def F lz_returnTo ((T D C X class) (dummy k v set)) wff #"E. k E. v ((yb_at D C ll_cont k /\ yb_at D X ll_value v) /\ T = lm_rt (lm_one v) k)")

		(theorem F lfOpC ((P Q D E F G V W class)) #"P = Q /\ (D = E /\ (F = G /\ V = W)) -> (ll_op P D F V <-> ll_op Q E G W)" (proof (by congr)))
		(theorem F lfAtC ((D E A B S T V W class)) #"D = E /\ (A = B /\ (S = T /\ V = W)) -> (yb_at D A S V <-> yb_at E B T W)" (proof (by congr)))
		(theorem F lfLookC ((G H I J K N V W class)) #"G = H /\ (I = J /\ (K = N /\ V = W)) -> (ll_look G I K V <-> ll_look H J N W)" (proof (by congr)))
		(theorem F lfListC ((D E L M A B class)) #"D = E /\ (L = M /\ A = B) -> (ll_list D L A <-> ll_list E M B)" (proof (by congr)))
		(theorem F lfEntersC ((P Q A B D E J K class)) #"P = Q /\ (A = B /\ (D = E /\ J = K)) -> (ll_enters P A D J <-> ll_enters Q B E K)" (proof (by congr)))
		(define step '(:steps (by decide ll_op ll_list ll_enters yb_at yb_set (same lfOpC lfAtC lfListC lfEntersC))))
		(def F local lfLetTo ((P T D X F J class) (dummy v set)) wff #"E. v (ll_op P D F v /\ T = ll_run (yb_set D X v) J)")
		(theorem F lfLetStep ((A O W class) (s e t d x f j set))
			#"s = ll_run d (yb_let x f j) /\ ll_go A O W s e t -> e = mz /\ lfLetTo W t d x f j" step)
		(theorem F lfArgsOkC ((D E A B class)) #"D = E /\ A = B -> (yb_argsOk D A <-> yb_argsOk E B)" (proof (by congr)))
		(define op '(:steps (by decide ll_look ll_enters yb_at yb_argsOk yb_args (same lfAtC lfLookC lfEntersC lfArgsOkC))))
		(theorem F lfConstOp ((W class) (d f v z set)) #"f = ll_const v /\ ll_op W d f z -> z = pr ll_value v" op)
		(def F local lfVarIs ((D G I K Z class) (dummy y v set)) wff #"E. y E. v ((yb_at D G ll_env y /\ ll_look y I K v) /\ Z = pr ll_value v)")
		(theorem F lfVarOp ((W class) (d f g i k z set)) #"f = ll_var g i k /\ ll_op W d f z -> lfVarIs d g i k z" op)
		(def F local lfFalseIs ((D X Z class) (dummy v b set)) wff
			#"E. v E. b ((yb_at D X ll_value v /\ (v = lm_false /\ b = u1 \/ ~ v = lm_false /\ b = mz)) /\ Z = pr (yb_bv u1) b)")
		(theorem F lfFalseOp ((W class) (d f v z set)) #"f = ll_isFalse v /\ ll_op W d f z -> lfFalseIs d v z" op)
		(theorem F lfLetC ((D X F2 G J class)) #"F2 = G -> ll_run D (yb_let X F2 J) = ll_run D (yb_let X G J)" (proof (by congr)))
		(theorem F lfRunC ((D X V W J class)) #"V = W -> ll_run (yb_set D X V) J = ll_run (yb_set D X W) J" (proof (by congr)))
		(theorem F lfLetToE ((P T D X F2 J class) (bound v set)) #"lfLetTo P T D X F2 J -> E. v (ll_op P D F2 v /\ T = ll_run (yb_set D X v) J)" 'Lid)
		(theorem F lfVarIsE ((D G I K Z class) (bound y v set)) #"lfVarIs D G I K Z -> E. y E. v ((yb_at D G ll_env y /\ ll_look y I K v) /\ Z = pr ll_value v)" 'Lid)
		(theorem F lfFalseIsE ((D X Z class) (bound v b set))
			#"lfFalseIs D X Z -> E. v E. b ((yb_at D X ll_value v /\ (v = lm_false /\ b = u1 \/ ~ v = lm_false /\ b = mz)) /\ Z = pr (yb_bv u1) b)" 'Lid)
		# a let of the op TREE, whose value w1 OP tells of; DONE gets this and the state after it
		(define (let-form tree op done)
			`(!! opsUse f1 (La1i ,(tset tree))
				,(note `(Lsyl lfLetStep (iand (mEqTrd ,(down 'anl) (Lsyl lfLetC (opsSym anr))) ,(down 'anr)))
					`(iand ,(fst 'anr) ,(open `(Lsyl (!! lfLetToE w1) ,(snd 'anr))
						(list '(w1) (done `(Lsyl ,op (iand ,(at 3 1) ,(fst 'anr))) (snd 'anr))))))))
		(theorem F pub lz_constStep ((A O W class) (s e t d x v j set))
			#"s = ll_run d (yb_let x (ll_const v) j) /\ ll_go A O W s e t -> e = mz /\ t = ll_run (yb_set d x (pr ll_value v)) j"
			(let-form '(15 0 . v) 'lfConstOp (λ (is to) (tr to `(Lsyl lfRunC ,is)))))
		(theorem F pub lz_varStep ((A O W class) (s e t d x g i k j set))
			#"s = ll_run d (yb_let x (ll_var g i k) j) /\ ll_go A O W s e t -> e = mz /\ lz_varTo t d x g i k j"
			(let-form '(15 1 g i . k) 'lfVarOp
				(λ (is to) (open `(Lsyl (!! lfVarIsE y1 v1) ,is)
					(list '(y1 v1) (ex '(y1 v1) `(iand ,(fst 'anr) ,(tr (down to) `(Lsyl lfRunC ,(snd 'anr))))))))))
		(theorem F pub lz_falseStep ((A O W class) (s e t d x v j set))
			#"s = ll_run d (yb_let x (ll_isFalse v) j) /\ ll_go A O W s e t -> e = mz /\ lz_falseTo t d x v j"
			(let-form '(15 5 . v) 'lfFalseOp
				(λ (is to) (open `(Lsyl (!! lfFalseIsE v1 b1) ,is)
					(list '(v1 b1) (ex '(v1 b1) `(iand ,(fst 'anr) ,(tr (down to) `(Lsyl lfRunC ,(snd 'anr))))))))))
		(theorem F pub lz_branchStep ((A O W class) (s e t d c j k set))
			#"s = ll_run d (yb_branch c j k) /\ ll_go A O W s e t -> e = mz /\ lz_branchTo t d c j k" step)
		(theorem F pub lz_returnStep ((A O W class) (s e t d c x set))
			#"s = ll_run d (ll_return c x) /\ ll_go A O W s e t -> e = mz /\ lz_returnTo t d c x" step)

		# -- The forms that make an object
		(def F lz_closureTo ((T D N Q B G K class) (dummy v set)) wff #"E. v (yb_at D G ll_env v /\ T = ll_run (yb_set D N (pr ll_value (lm_clo Q B mz v))) K)")
		(def F lz_recTo ((T D N R G K class) (dummy v set)) wff #"E. v (yb_at D G ll_env v /\ T = ll_run (yb_set D N (pr ll_env (lm_pair (ll_group R) v))) K)")
		(def F lz_frameTo ((T D N B A K class)) wff #"yb_argsOk D A /\ T = ll_run (yb_set D N (pr ll_cont (pr B (yb_args D A)))) K")
		(def F lz_applyTo ((T D H L C class) (dummy k v a set)) wff
			#"E. k E. v E. a (((yb_at D C ll_cont k /\ yb_at D H ll_value v) /\ ll_list D L a) /\ T = lm_ap v a k)")
		(def F local lfCloIs ((D N B G Z class) (dummy v set)) wff #"E. v (yb_at D G ll_env v /\ Z = pr ll_value (lm_clo N B mz v))")
		(def F local lfRecIs ((D R G Z class) (dummy v set)) wff #"E. v (yb_at D G ll_env v /\ Z = pr ll_env (lm_pair (ll_group R) v))")
		(theorem F lfCloIsE ((D N B G Z class) (bound v set)) #"lfCloIs D N B G Z -> E. v (yb_at D G ll_env v /\ Z = pr ll_value (lm_clo N B mz v))" 'Lid)
		(theorem F lfRecIsE ((D R G Z class) (bound v set)) #"lfRecIs D R G Z -> E. v (yb_at D G ll_env v /\ Z = pr ll_env (lm_pair (ll_group R) v))" 'Lid)
		(theorem F lfCloOp ((W class) (d f n b g z set)) #"f = ll_closure n b g /\ ll_op W d f z -> lfCloIs d n b g z" op)
		(theorem F lfRecOp ((W class) (d f r g z set)) #"f = ll_rec r g /\ ll_op W d f z -> lfRecIs d r g z" op)
		(def F local lfFrameIs ((D B A Z class) (dummy a set)) wff #"E. a (a = A /\ (yb_argsOk D a /\ Z = pr ll_cont (pr B (yb_args D a))))")
		(theorem F lfFrameIsE ((D B A Z class) (bound a set)) #"lfFrameIs D B A Z -> E. a (a = A /\ (yb_argsOk D a /\ Z = pr ll_cont (pr B (yb_args D a))))" 'Lid)
		(theorem F lfFrameIsC ((D B Z class) (a c set)) #"c = a -> (yb_argsOk D c /\ Z = pr ll_cont (pr B (yb_args D c)) <-> yb_argsOk D a /\ Z = pr ll_cont (pr B (yb_args D a)))"
			(proof (by congr)))
		(theorem F lfFrameHas ((W class) (d f b a z set)) #"f = ll_frame b a /\ ll_op W d f z -> lfFrameIs d b a z" op)
		(theorem F lfFrameOp ((W class) (d f b a z set)) #"f = ll_frame b a /\ ll_op W d f z -> yb_argsOk d a /\ z = pr ll_cont (pr b (yb_args d a))"
			(open '(Lsyl (!! lfFrameIsE a1) lfFrameHas) (list '(a1) `(mpbid (Lsyl lfFrameIsC ,(fst 'anr)) ,(snd 'anr)))))
		(define (one-value rule)
			(λ (is to) (open `(Lsyl (!! ,rule v1) ,is) (list '(v1) (ex '(v1) `(iand ,(fst 'anr) ,(tr (down to) `(Lsyl lfRunC ,(snd 'anr)))))))))
		(theorem F pub lz_closureStep ((A O W class) (s e t d x n b g j set))
			#"s = ll_run d (yb_let x (ll_closure n b g) j) /\ ll_go A O W s e t -> e = mz /\ lz_closureTo t d x n b g j"
			(let-form '(15 2 n b . g) 'lfCloOp (one-value 'lfCloIsE)))
		(theorem F pub lz_recStep ((A O W class) (s e t d x r g j set))
			#"s = ll_run d (yb_let x (ll_rec r g) j) /\ ll_go A O W s e t -> e = mz /\ lz_recTo t d x r g j"
			(let-form '(15 3 r . g) 'lfRecOp (one-value 'lfRecIsE)))
		(theorem F pub lz_frameStep ((A O W class) (s e t d x b a j set))
			#"s = ll_run d (yb_let x (ll_frame b a) j) /\ ll_go A O W s e t -> e = mz /\ lz_frameTo t d x b a j"
			(let-form '(15 4 b . a) 'lfFrameOp (λ (is to) `(iand ,(fst is) ,(tr to `(Lsyl lfRunC ,(snd is)))))))
		(theorem F pub lz_applyStep ((A O W class) (s e t d f l c set))
			#"s = ll_run d (ll_apply f l c) /\ ll_go A O W s e t -> e = mz /\ lz_applyTo t d f l c" step)
		))
