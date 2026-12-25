# Runs of the machine of the meaning in silence, and 1 step more by each form of state
(define-library (frontend lisp push silent)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source fine) add-theorem)
		(prefix (only (backend amd64-bootstrap proof sim refines) F) backend/amd64-bootstrap/proof/sim/refines:)
		(prefix (only (frontend lisp push ops) F) frontend/lisp/push/ops:))
	(export F rule)
	(begin
		(define F (unit "frontend/lisp/push/silent"))
		(import-unit F frontend/lisp/push/ops:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/refines:F)
		(define (same c) `(exp (Lsyl ,c (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lpuC ((Q O class) (s y a b set))
			#"s = a /\ y = b -> (pr s y e. lm_step Q O \/ ~ s = mz /\ y = pr lm_gaveUp mz <-> pr a b e. lm_step Q O \/ ~ a = mz /\ b = pr lm_gaveUp mz)"
			(proof (by congr)))
		(theorem F lpuLimited ((Q O class) (s y set)) #"iterEdge s y (lm_stepLimited Q O) <-> pr s y e. lm_step Q O \/ ~ s = mz /\ y = pr lm_gaveUp mz"
			`(!! relationAt a b ,(same 'lpuC)))
		(theorem F lpuSilentC ((S class) (s y a b set)) #"s = a /\ y = b -> (pr s (pr mz y) e. S <-> pr a (pr mz b) e. S)" (proof (by congr)))
		(theorem F lpuSilent ((S class) (s t set)) #"iterEdge s t (abp_simSilent S) <-> pr s (pr mz t) e. S"
			`(!! relationAt a b ,(same 'lpuSilentC)))

		# -- 1 step: one of the machine, and that it gives up
		(define named `(sylc xPairEq ,refl anr))
		(define (limited e side) `(!! opsUse y (La1i ,e) (sylc xElL ,named(Lsyl (bi1i xEdge) (Lsyl (bi2i lpuLimited) ,side)))))
		(theorem F lpuStep ((Q O class) (s e t set)) #"pr s (pr e t) e. lm_step Q O -> pr s (pr e t) e. lm_stepLimited Q O"
			(limited (tset '(e . t)) `(orld (sylc xElL (opsSym ,named) anl))))
		(theorem F lpuGivesUp ((Q O class) (s set)) #"~ s = mz -> pr s (pr lm_gaveUp mz) e. lm_stepLimited Q O"
			(limited (tset '((4 . 0) . 0)) '(orrd Lid)))
		(theorem F lpuGoes ((Q O class) (s e t set)) #"lm_go Q O s e t -> pr s (pr e t) e. lm_stepLimited Q O"
			`(Lsyl lpuStep (mpbird (Lsyl (lmStepAt xSetS) ,refl) orl)))
		(theorem F lpuEdge ((Q O class) (s e t set)) #"lm_go Q O s e t /\ e = mz -> iterEdge s t (abp_simSilent (lm_stepLimited Q O))"
			`(Lsyl (bi2i lpuSilent) (sylc xElL (sylc xPairEq ,refl (sylc xPairEq anr ,refl)) (Lsyl lpuGoes anl))))

		# -- Runs, between classes
		(theorem F lpuOneMore ((S class) (b set) (bound v w set))#"abp_simSilentRun S b v /\ iterEdge v w (abp_simSilent S) -> abp_simSilentRun S b w"
			'(imp (!! eex n (exp (Lmpd (La1i (!! successorExists m)) (Lcom12 (!! eex m
				(exp (Lsyl (!! iex m) (Lmpd (Lsyl anr anr) (sylc foldSucc (Lsyl anl anr) anl)))))))))))
		(def F local lpuTo ((Q O S T class) (dummy b d set)) wff #"E. b E. d ((b = S /\ d = T) /\ abp_simSilentRun (lm_stepLimited Q O) b d)")
		(theorem F lpuToC ((Q O S T U V class)) #"S = T /\ U = V -> (lpuTo Q O S U <-> lpuTo Q O T V)" (proof (by congr)))
		(theorem F lpuRunC ((S class) (b d c e set)) #"b = c /\ d = e -> (abp_simSilentRun S b d <-> abp_simSilentRun S c e)"
			'(!! exeqd n (bitrd (Lsyl foldInit (Lsyl (bi1i mSetEq) anl)) (Lsyl foldR (Lsyl (bi1i mSetEq) anr)))))
		(theorem F lpuNone ((Q O class) (s t set)) #"t = s -> lpuTo Q O s t"
			`(!! xPut b xSetS (!! xPut d xSetS
				(iand (iand ,(at 2 1) anr) (Lsyl abp_simSilent0 ,(tr 'anr (tr (up 2) (sym (at 2 1)))))))))
		(theorem F lpuNext ((Q O S class) (t e u set)) #"lpuTo Q O S t /\ (lm_go Q O t e u /\ e = mz) -> lpuTo Q O S u"
			(let ((run (snd (fst (up 2)))) (is (fst (fst (up 2)))) (go (snd (up 2))))
				`(imp (!! eex b (!! eex d (exp (!! xPut b1 xSetS (!! xPut d1 xSetS
					(iand (iand ,(tr (at 2 1) (fst is)) anr)
						(mpbird (Lsyl lpuRunC (iand ,(at 2 1) ,refl))
							(Lsyl lpuOneMore (iand ,run
								(Lsyl lpuEdge (iand (mpbird (Lsyl lmGoC (iand (iand ,(snd is) ,refl) anr)) ,(fst go)) ,(snd go)))))))))))))))
		# 1 step more by the rule NAME from the state FROM to TO, both classes with their tuples, where SIDE holds
		(theorem F lpuBindsC ((Q R A B G H J K class)) #"Q = R /\ (A = B /\ (G = H /\ J = K)) -> (lm_binds Q A G J <-> lm_binds R B H K)" (proof (by congr)))
		(define go '(:steps (by decide lm_binds (same lpuBindsC))))
		(define (rule u name names from tuple to tuple2 side)
			(let* ((go-name (string->symbol (str name "Go"))) (sets `((Q O class) (,@names t e u set)))
					(u (add-theorem u go-name sets (str "(t = " from " /\\ (e = mz /\\ u = " to ")) /\\ " side " -> lm_go Q O t e u") go)))
				(add-theorem u name `((Q O S class) (,@names set)) (str "lpuTo Q O S (" from ") /\\ " side " -> lpuTo Q O S (" to ")")
					`(!! opsUse t (La1i ,(tset tuple)) (!! opsUse u (La1i ,(tset tuple2)) (!! opsUse e (La1i ,(num-set 0))
						(mpbid (Lsyl lpuToC (iand ,refl ,(at 3 2)))
							(Lsyl lpuNext (iand (mpbird (Lsyl lpuToC (iand ,refl ,(at 3 1))) ,(fst (up 3)))
								(iand (Lsyl ,go-name (iand (iand ,(at 3 1) (iand ,(at 3 3) ,(at 3 2))) ,(snd (up 3)))) ,(at 3 3)))))))))))
		(define F
			(fold (λ (u r) (apply rule (cons u r))) F
				'((lpuVar (x w g k) "lm_ev (lm_var x) g k" (0 (0 . x) g . k) "lm_rt (lm_one w) k" (1 (2 w 0 . 0) . k) "pr x w e. g")
					(lpuConst (v g k) "lm_ev (lm_const v) g k" (0 (1 . v) g . k) "lm_rt (lm_one v) k" (1 (2 v 0 . 0) . k) "mz = mz")
					(lpuLam (q b g k) "lm_ev (lm_lam q b) g k" (0 (2 q . b) g . k) "lm_rt (lm_one (lm_clo q b mz g)) k" (1 (2 (3 (q . b) 0 . g) 0 . 0) . k) "mz = mz")
					(lpuRec (r b g h k) "lm_ev (lm_rec r b) g k" (0 (3 r . b) g . k) "lm_ev b h k" (0 b h . k) "h = lm_recEnv r g")
					(lpuIf (a b c g k) "lm_ev (lm_if a b c) g k" (0 (4 a b . c) g . k) "lm_ev a g (pr (lm_kIf b c g) k)" (0 a g (1 b c . g) . k) "mz = mz")
					(lpuCall (a g k) "lm_ev (lm_call a) g k" (0 (5 . a) g . k) "lm_ev a g (pr lm_kCall k)" (0 a g (0 . 0) . k) "mz = mz")
					(lpuEnd (g k) "lm_ev lm_end g k" (0 (6 . 0) g . k) "lm_rt (lm_one lm_nil) k" (1 (2 (0 . 0) 0 . 0) . k) "mz = mz")
					(lpuArg (a b g k) "lm_ev (lm_arg a b) g k" (0 (7 a . b) g . k) "lm_ev a g (pr (lm_kArg b g) k)" (0 a g (2 b . g) . k) "mz = mz")
					(lpuSeq (a b g k) "lm_ev (lm_seq a b) g k" (0 (8 a . b) g . k) "lm_ev a g (pr (lm_kSeq b g) k)" (0 a g (5 b . g) . k) "mz = mz")
					(lpuRtSeq (v b g k) "lm_rt (lm_one v) (pr (lm_kSeq b g) k)" (1 (2 v 0 . 0) (5 b . g) . k) "lm_ev b g k" (0 b g . k) "mz = mz")
					(lpuRtThen (v f k) "lm_rt (lm_one v) (pr (lm_kThen f) k)" (1 (2 v 0 . 0) (7 . f) . k) "lm_ap f (lm_one v) (pr lm_kRun k)" (2 f (2 v 0 . 0) (6 . 0) . k) "mz = mz")
					(lpuRtCall (f a k) "lm_rt (lm_one (lm_pair f a)) (pr lm_kCall k)" (1 (2 (2 f . a) 0 . 0) (0 . 0) . k) "lm_ap f a k" (2 f a . k) "mz = mz")
					(lpuTrue (v b c g k) "lm_rt (lm_one v) (pr (lm_kIf b c g) k)" (1 (2 v 0 . 0) (1 b c . g) . k) "lm_ev b g k" (0 b g . k) "~ v = lm_false")
					(lpuFalse (v b c g k) "lm_rt (lm_one v) (pr (lm_kIf b c g) k)" (1 (2 v 0 . 0) (1 b c . g) . k) "lm_ev c g k" (0 c g . k) "v = lm_false")
					(lpuRtArg (v b g k) "lm_rt (lm_one v) (pr (lm_kArg b g) k)" (1 (2 v 0 . 0) (2 b . g) . k) "lm_ev b g (pr (lm_kRest v) k)" (0 b g (3 . v) . k) "mz = mz")
					(lpuRtRest (v a k) "lm_rt (lm_one v) (pr (lm_kRest a) k)" (1 (2 v 0 . 0) (3 . a) . k) "lm_rt (lm_one (lm_pair a v)) k" (1 (2 (2 a . v) 0 . 0) . k) "mz = mz")
					(lpuClo (q b r g a j h k) "lm_ap (lm_clo q b r g) a k" (2 (3 (q . b) r . g) a . k) "lm_ev b h k" (0 b h . k) "(j = lm_recEnv r g /\\ lm_binds q a j h)"))))))
