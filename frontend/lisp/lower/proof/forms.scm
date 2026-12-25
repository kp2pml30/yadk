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
		(def F lz_hasBody ((W B class) (dummy k set)) wff #"E. k ll_enters W B (ll_entry mz mz) k")
		(def F lz_hasBodies ((W R class) (dummy i n b set)) wff #"A. i A. n A. b (pr i (pr n b) e. R -> lz_hasBody W b)")
		(def F lz_hasFrame ((W B D A class) (dummy x k set)) wff
			#"(yb_argsOk D A /\ ~ E. x pr mz x e. A) /\ E. k ll_enters W B (ll_resume (yb_args D A) mz) k")
		(def F lz_closureTo ((W T D N Q B G K class) (dummy v set)) wff
			#"E. v ((yb_at D G ll_env v /\ lz_hasBody W B) /\ T = ll_run (yb_set D N (pr ll_value (lm_clo Q B mz v))) K)")
		(def F lz_recTo ((W T D N R G K class) (dummy v set)) wff
			#"E. v ((yb_at D G ll_env v /\ lz_hasBodies W R) /\ T = ll_run (yb_set D N (pr ll_env (lm_pair (ll_group R) v))) K)")
		(def F lz_frameTo ((W T D N B A K class)) wff #"lz_hasFrame W B D A /\ T = ll_run (yb_set D N (pr ll_cont (pr B (yb_args D A)))) K")
		(def F lz_applyTo ((T D H L C class) (dummy k v a set)) wff
			#"E. k E. v E. a (((yb_at D C ll_cont k /\ yb_at D H ll_value v) /\ ll_list D L a) /\ T = lm_ap v a k)")
		# `ll_op` with names for the parts with quantifiers, which `decide` only takes as atoms
		(def F local lfNoZero ((A class) (dummy x set)) wff #"~ E. x pr mz x e. A")
		(def F local lfRows ((P D F2 V class) (dummy v g e i j n b k r a x z set)) wff
			(flat #"E. v (F2 = ll_const v /\ V = pr ll_value v) \/ E. g E. e (yb_at D g ll_env e /\ (
				E. i E. j E. v (F2 = ll_var g i j /\ (ll_look e i j v /\ V = pr ll_value v)) \/
				E. n E. b E. k (F2 = ll_closure n b g /\ (ll_enters P b (ll_entry mz mz) k /\ V = pr ll_value (lm_clo n b mz e))) \/
				E. r (F2 = ll_rec r g /\ (lz_hasBodies P r /\ V = pr ll_env (lm_pair (ll_group r) e))) \/
				E. x E. v (F2 = ll_bind g x /\ (yb_at D x ll_value v /\ V = pr ll_env (lm_pair (ll_args (lm_one v)) e))))) \/
				E. b E. a E. k (F2 = ll_frame b a /\ (((yb_argsOk D a /\ lfNoZero a) /\ ll_enters P b (ll_resume (yb_args D a) mz) k) /\
					V = pr ll_cont (pr b (yb_args D a)))) \/
				E. x E. v E. z (F2 = ll_isFalse x /\ (yb_at D x ll_value v /\
					(V = pr (yb_bv u1) z /\ (v = lm_false /\ z = u1 \/ ~ v = lm_false /\ z = mz))))"))
		(theorem F lfRowsIs ((P D F2 V class)) #"ll_op P D F2 V -> lfRows P D F2 V" 'Lid)
		(theorem F lfNoZeroC ((A B class)) #"A = B -> (lfNoZero A <-> lfNoZero B)" (proof (by congr)))
		(theorem F lfBodiesC ((P Q R S class)) #"P = Q /\ R = S -> (lz_hasBodies P R <-> lz_hasBodies Q S)" (proof (by congr)))
		(define op-rows '(:steps (by decide ll_look ll_enters yb_at yb_argsOk yb_args lfNoZero lz_hasBodies
			(same lfAtC lfLookC lfEntersC lfArgsOkC lfNoZeroC lfBodiesC))))
		(define (by-rows rule) `(Lsyl ,rule (iand anl (Lsyl lfRowsIs anr))))
		(define frame-text #"((yb_argsOk D a /\ lfNoZero a) /\ ll_enters W c (ll_resume (yb_args D a) mz) k) /\ Z = pr ll_cont (pr c (yb_args D a))")
		(def F local lfCloIs ((W D N B G Z class) (dummy v k set)) wff #"E. v E. k ((yb_at D G ll_env v /\ ll_enters W B (ll_entry mz mz) k) /\ Z = pr ll_value (lm_clo N B mz v))")
		(def F local lfRecIs ((W D R G Z class) (dummy r v set)) wff
			#"E. r E. v (r = R /\ ((yb_at D G ll_env v /\ lz_hasBodies W r) /\ Z = pr ll_env (lm_pair (ll_group r) v)))")
		(theorem F lfCloIsE ((W D N B G Z class) (bound v k set))
			#"lfCloIs W D N B G Z -> E. v E. k ((yb_at D G ll_env v /\ ll_enters W B (ll_entry mz mz) k) /\ Z = pr ll_value (lm_clo N B mz v))" 'Lid)
		(theorem F lfRecIsE ((W D R G Z class) (bound r v set))
			#"lfRecIs W D R G Z -> E. r E. v (r = R /\ ((yb_at D G ll_env v /\ lz_hasBodies W r) /\ Z = pr ll_env (lm_pair (ll_group r) v)))" 'Lid)
		(theorem F lfRecIsC ((W Z V class) (r c set)) #"c = r -> (lz_hasBodies W c /\ Z = pr ll_env (lm_pair (ll_group c) V) <-> lz_hasBodies W r /\ Z = pr ll_env (lm_pair (ll_group r) V))"
			(proof (by congr)))
		(theorem F lfCloOp ((W class) (d f n b g z set)) #"f = ll_closure n b g /\ ll_op W d f z -> lfCloIs W d n b g z" op)
		(theorem F lfRecHas ((W class) (d f r g z set)) #"f = ll_rec r g /\ lfRows W d f z -> lfRecIs W d r g z" op-rows)
		(theorem F lfRecOp ((W class) (d f r g z set)) #"f = ll_rec r g /\ ll_op W d f z -> lfRecIs W d r g z" (by-rows 'lfRecHas))
		(def F local lfFrameIs ((W D B A Z class) (dummy a c x k set)) wff (str "E. a E. c E. k ((a = A /\\ c = B) /\\ (" frame-text "))"))
		(theorem F lfFrameIsE ((W D B A Z class) (bound a c x k set)) (str "lfFrameIs W D B A Z -> E. a E. c E. k ((a = A /\\ c = B) /\\ (" frame-text "))") 'Lid)
		(theorem F lfFrameIsC ((W D Z class) (a b c e set)) #"a = b /\ c = e -> (lz_hasFrame W c D a /\ Z = pr ll_cont (pr c (yb_args D a)) <-> lz_hasFrame W e D b /\ Z = pr ll_cont (pr e (yb_args D b)))"
			(proof (by congr)))
		(theorem F lfFrameHas ((W class) (d f b a z set)) #"f = ll_frame b a /\ lfRows W d f z -> lfFrameIs W d b a z" op-rows)
		(theorem F lfFrameOne ((W D B A class) (bound x k set)) #"(yb_argsOk D A /\ ~ E. x pr mz x e. A) /\ ll_enters W B (ll_resume (yb_args D A) mz) k -> lz_hasFrame W B D A"
			`(iand anl (Lsyl (!! iex k) anr)))
		(theorem F lfFrameOp ((W class) (d f b a z set)) #"f = ll_frame b a /\ ll_op W d f z -> lz_hasFrame W b d a /\ z = pr ll_cont (pr b (yb_args d a))"
			(open `(Lsyl (!! lfFrameIsE a1 c1 x1 k1) ,(by-rows 'lfFrameHas)) (list '(a1 c1 k1)
				`(mpbid (Lsyl lfFrameIsC ,(fst 'anr)) (iand (Lsyl (!! lfFrameOne x1 k1) ,(fst (snd 'anr))) ,(snd (snd 'anr)))))))
		(theorem F lfBody ((W B class) (bound k set)) #"ll_enters W B (ll_entry mz mz) k -> lz_hasBody W B" '(!! iex k))
		(theorem F pub lz_closureStep ((A O W class) (s e t d x n b g j set))
			#"s = ll_run d (yb_let x (ll_closure n b g) j) /\ ll_go A O W s e t -> e = mz /\ lz_closureTo W t d x n b g j"
			(let-form '(15 2 n b . g) 'lfCloOp
				(λ (is to) (open `(Lsyl (!! lfCloIsE v1 k1) ,is)
					(list '(v1 k1) (ex '(v1)
						`(iand (iand ,(fst (fst 'anr)) (Lsyl (!! lfBody k1) ,(snd (fst 'anr)))) ,(tr (down to) `(Lsyl lfRunC ,(snd 'anr))))))))))
		(theorem F pub lz_recStep ((A O W class) (s e t d x r g j set))
			#"s = ll_run d (yb_let x (ll_rec r g) j) /\ ll_go A O W s e t -> e = mz /\ lz_recTo W t d x r g j"
			(let-form '(15 3 r . g) 'lfRecOp
				(λ (is to) (open `(Lsyl (!! lfRecIsE r1 v1) ,is)
					(list '(r1 v1) (let ((is `(mpbid (Lsyl lfRecIsC ,(fst 'anr)) (iand ,(snd (fst (snd 'anr))) ,(snd (snd 'anr))))))
						(ex '(v1) `(iand (iand ,(fst (fst (snd 'anr))) ,(fst is)) ,(tr (down to) `(Lsyl lfRunC ,(snd is)))))))))))
		(theorem F pub lz_frameStep ((A O W class) (s e t d x b a j set))
			#"s = ll_run d (yb_let x (ll_frame b a) j) /\ ll_go A O W s e t -> e = mz /\ lz_frameTo W t d x b a j"
			(let-form '(15 4 b . a) 'lfFrameOp (λ (is to) `(iand ,(fst is) ,(tr to `(Lsyl lfRunC ,(snd is)))))))
		(theorem F pub lz_applyStep ((A O W class) (s e t d f l c set))
			#"s = ll_run d (ll_apply f l c) /\ ll_go A O W s e t -> e = mz /\ lz_applyTo t d f l c" step)
		))
