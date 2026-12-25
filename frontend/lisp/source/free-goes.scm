# Where the eager machine has a step, a tidy state that stands for the same has one too: of the same kind, or a look at a suspension
(define-library (frontend lisp source free-goes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) show add-theorem add-lifted)
		(only (frontend lisp source free-relation) same)
		(only (frontend lisp source free-tidy) tidy add-induction)
		(only (frontend lisp source free-progress) add-from-eager)
		(prefix (only (frontend lisp source free-progress) F) frontend/lisp/source/free-progress:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-goes"))
		(import-unit F frontend/lisp/source/free-progress:F)
		(define (named s . l) (string->symbol (fold str s l)))
		(define (sets names) (list (append names '(set))))
		(define (exist names s) (foldr (λ (x s) (str "E. " x " " s)) s names))
		(define (add-def u name binders value) (put u 'decls (cons (list 'def name 'local (def-text name binders 'wff value) #false) (get u 'decls '()))))

		# -- A quiet step
		(def F local lfzSteps ((S class) (dummy t set)) wff #"E. t (lfrFreeP S t /\ ~ t = mz)")
		(theorem F lfzStepsIn ((bound t set) (s set)) #"lfrFreeP s t /\ ~ t = mz -> lfzSteps s" '(!! iex t))
		(theorem F lfzLazy ((bound t set) (s set)) #"lfcLazy s t /\ ~ t = mz -> lfzSteps s"
			`(Lsyl (!! lfzStepsIn t) (iand (!! xPut e ,(num-set 0) (iand anr (orrd (iand anr (Lsyl lfcToLazy ,(fst (up 1))))))) anr)))
		# a state that looks at a suspension may evaluate it
		(define F (add-theorem F 'lfzIsOn '((t e g k set)) #"t = lm_ev e g k /\ t = mz -> mz = u1" '(:steps (by decide))))
		(theorem F lfzAsksC ((S W A B class) (e g u set)) #"A = e /\ B = g -> (lf_looks (lf_sus A B) mz S u /\ W = lm_ev A B (pr (lf_kLook (lf_sus A B) S) mz) <-> lf_looks (lf_sus e g) mz S u /\ W = lm_ev e g (pr (lf_kLook (lf_sus e g) S) mz))"
			(proof (by congr)))
		(theorem F lfzAsksIn ((e g s u t set)) #"lf_looks (lf_sus e g) mz s u /\ t = lm_ev e g (pr (lf_kLook (lf_sus e g) s) mz) -> lfcAsks s t"
			`(!! xPut e1 (! xSetS e) (!! xPut g1 (! xSetS g) (!! xPut u1 (! xSetS u)
				,(note `(mpbird (Lsyl lfzAsksC (iand ,(at 3 1) ,(at 3 2))) ,(up 3))
					`(iand (mpbird (Lsyl lfcLooksC (iand ,refl (iand ,refl (iand ,refl ,(at 4 3))))) ,(fst 'anr)) ,(snd 'anr)))))))
		(theorem F lfzLooks ((e g s u set)) #"lf_looks (lf_sus e g) mz s u -> lfzSteps s"
			`(!! opsUse t1 (La1i ,(tset '(0 e g (8 (12 e . g) . s) . 0)))
				(Lsyl (!! lfzLazy t1) (iand (orld (orrd (Lsyl lfzAsksIn (iand anl anr))))
					(!! opsUse k (La1i ,(tset '((8 (12 e . g) . s) . 0)))
						(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfzIsOn (iand ,(tr (at 3 1) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 3 2)))))) anr))))))))))

		# -- The looks. NAME NAMES FORM where its hole `_` is what holds a suspension, which is `hole` of the lemmas, STATE as a tuple, LISTED if a list holds it
		(define (fill t x) (cond ((pair? t) (cons (fill (car t) x) (fill (cdr t) x))) ((eq? t '_) x) (else t)))
		(define (letters s) (cons 10 (foldr (λ (c l) (ilist 2 (cons 8 c) l)) '(0 . 0) (string->list s))))
		(define op (letters "op"))
		(define looks
			`((Fun (a k) (lm_ap _ a k) (2 _ a . k) #false) (In (n k) (lm_rt (lm_one (lp_typed n _)) (pr lm_kRun k)) (1 (2 (11 n . _) 0 . 0) (6 . 0) . k) #false)
				(Op (a k) (lm_rt (lm_one (la_op _ a)) (pr lm_kRun k)) (1 (2 (11 ,op 2 _ . a) 0 . 0) (6 . 0) . k) #false)
				(Text (n k) (lm_rt (lm_one (la_op n (lm_one (lp_typed ln_utf8 _)))) (pr lm_kRun k)) (1 (2 (11 ,op 2 n 2 (11 ,(letters "utf8") . _) 0 . 0) 0 . 0) (6 . 0) . k) #false)
				(Args (n k) (lm_ap (lm_prim n) _ k) (2 (6 . n) _ . k) #true) (Octets (k) (lm_ap (lm_prim lp_ofList) (lm_one _) k) (2 (6 . 18) (2 _ 0 . 0) . k) #true)
				(Last (f k) (lm_ap lm_apply (lp_two f _) k) (2 (5 . 2) (2 f 2 _ 0 . 0) . k) #true)
				(Takes (n k) (lm_rt (lm_one (la_op n _)) (pr lm_kRun k)) (1 (2 (11 ,op 2 n . _) 0 . 0) (6 . 0) . k) #true)))
		(theorem F lfzInC ((S V L M A B C D class)) #"S = A /\ (V = B /\ (L = C /\ M = D)) -> (lf_inList S V L M <-> lf_inList A B C D)" (proof (by congr)))
		(define (is-look r)(named "lfzIs" (car r)))
		(define F
			(fold
				(λ (u r)
					(lets ((n (λ (s) (named s (car r)))) (names (cadr r)) (form (caddr r)) (listed? (list-ref r 4)))
						(add-def u (is-look r) (list '(S class) (cons 'dummy (append names '(l e g set))))
							(if listed? (exist (append names '(l)) (str "(S = " (show (fill form 'l)) " /\\ lf_holds l)"))
								(exist (append names '(e g)) (str "S = " (show (fill form '(lf_sus e g)))))))))
				F looks))
		(define F
			(fold
				(λ (u r)
					(lets ((n (λ (s) (named s (car r)))) (names (cadr r)) (form (caddr r)) (listed? (list-ref r 4)))
						(add-theorem u (n "lfzAt") (sets (append names (append (if listed? '(l m) '()) '(e g r v s u))))
							(str "((r = lf_sus e g /\\ v = mz) /\\ " (if listed? "lf_inList r v l m" "mz = mz") ") /\\ (s = " (show (fill form (if listed? 'l '(lf_sus e g))))
								" /\\ u = " (show (fill form (if listed? 'm 'mz))) ") -> lf_looks (lf_sus e g) mz s u")
							'(:steps (by decide lf_inList (same lfzInC))))))
				F looks))
		(define F
			(fold
				(λ (u r)
					(lets ((n (λ (s) (named s (car r)))) (names (cadr r)) (form (caddr r)) (tuple (list-ref r 3)) (listed? (list-ref r 4)) (sus '(12 e . g)))
						(add-theorem u (n "lfzOn") '((s set)) (str (is-look r) " s -> lfzSteps s")
							(open 'Lid
								(list (append names (if listed? '(l) '(e g)))
									(let ((then
												(λ (d l m held)
													# facts: r, v, then the set of u
													`(!! opsUse r (La1i ,(tset sus)) (!! opsUse v (La1i ,(num-set 0)) (!! opsUse u (La1i ,(tset (fill tuple m)))
														(Lsyl lfzLooks (Lsyl ,(n "lfzAt") (iand (iand (iand ,(at 3 1) ,(at 3 2)) ,held) (iand ,l ,(at 3 3)))))))))))
										(if listed?
											(open (snd 'anr)
												(list '(e g b)
													(then 0 (fst (at 5 1)) 'b `(mpbird (Lsyl lfzInC (iand ,(at 3 1) (iand ,(at 3 2) (iand ,refl ,refl)))) ,(at 4 1)))))
											(then 0 (at 4 1) 0 '(La1i mEqId)))))))))
				F looks))

		# -- The machine's own steps. NAME RELATION NAMES FORM WHEN NEXT its TUPLE
		(define recs '(the h (lfcRecSet xSetS xSetS)))
		(define rows
			`((Var "lm_evStep" (x g k a) (lm_ev (lm_var x) g k) "pr x a e. g" (lm_rt (lm_one a) k) (1 (2 a 0 . 0) . k)) (Const "lm_evStep" (a g k) (lm_ev (lm_const a) g k) #false (lm_rt (lm_one a) k) (1 (2 a 0 . 0) . k))
				(Lam "lm_evStep" (a b g k) (lm_ev (lm_lam a b) g k) #false (lm_rt (lm_one (lm_clo a b mz g)) k) (1 (2 (3 (a . b) 0 . g) 0 . 0) . k))
				(Rec "lm_evStep" (r b g k) (lm_ev (lm_rec r b) g k) #false (lm_ev b (lm_recEnv r g) k) (0 b ,recs . k)) (If "lm_evStep" (a b c g k) (lm_ev (lm_if a b c) g k) #false (lm_ev a g (pr (lm_kIf b c g) k)) (0 a g (1 b c . g) . k))
				(Call "lm_evStep" (a g k) (lm_ev (lm_call a) g k) #false (lm_ev a g (pr lm_kCall k)) (0 a g (0 . 0) . k)) (End "lm_evStep" (g k) (lm_ev lm_end g k) #false (lm_rt (lm_one lm_nil) k) (1 (2 (0 . 0) 0 . 0) . k))
				(Arg "lm_evStep" (a b g k) (lm_ev (lm_arg a b) g k) #false (lm_ev a g (pr (lm_kArg b g) k)) (0 a g (2 b . g) . k)) (Seq "lm_evStep" (a b g k) (lm_ev (lm_seq a b) g k) #false (lm_ev a g (pr (lm_kSeq b g) k)) (0 a g (5 b . g) . k))
				(RCall "lm_rtStep" (f a k) (lm_rt (lm_one (lm_pair f a)) (pr lm_kCall k)) #false (lm_ap f a k) (2 f a . k))
				(RYes "lm_rtStep" (v b c g k) (lm_rt (lm_one v) (pr (lm_kIf b c g) k)) "~ v = lm_false" (lm_ev b g k) (0 b g . k)) (RNo "lm_rtStep" (v b c g k) (lm_rt (lm_one v) (pr (lm_kIf b c g) k)) "v = lm_false" (lm_ev c g k) (0 c g . k))
				(RArg "lm_rtStep" (v b g k) (lm_rt (lm_one v) (pr (lm_kArg b g) k)) #false (lm_ev b g (pr (lm_kRest v) k)) (0 b g (3 . v) . k)) (RRest "lm_rtStep" (v a k) (lm_rt (lm_one v) (pr (lm_kRest a) k)) #false (lm_rt (lm_one (lm_pair a v)) k) (1 (2 (2 a . v) 0 . 0) . k))
				(RRecv "lm_rtStep" (v f k) (lm_rt v (pr (lm_kRecv f) k)) #false (lm_ap f v k) (2 f v . k)) (RSeq "lm_rtStep" (v b g k) (lm_rt (lm_one v) (pr (lm_kSeq b g) k)) #false (lm_ev b g k) (0 b g . k))
				(RThen "lm_rtStep" (v f k) (lm_rt (lm_one v) (pr (lm_kThen f) k)) #false (lm_ap f (lm_one v) (pr lm_kRun k)) (2 f (2 v 0 . 0) (6 . 0) . k))
				(AClo "lm_apStep" (q b r g a h k) (lm_ap (lm_clo q b r g) a k) "lm_binds q a (lm_recEnv r g) h" (lm_ev b h k) (0 b h . k)) (AValues "lm_apStep" (a k) (lm_ap lm_values a k) #false (lm_rt a k) (1 a . k))
				(ACwv "lm_apStep" (f b k) (lm_ap lm_cwv (lp_two f b) k) #false (lm_ap f lm_nil (pr (lm_kRecv b) k)) (2 f (0 . 0) (4 . b) . k)) (AList "lm_apStep" (f a k) (lm_ap lm_apply (lp_two f a) k) "lm_isList a" (lm_ap f a k) (2 f a . k))
				(APrim "lfcCalls" (n a v u k) (lm_ap (lm_prim n) a k) "(u = lm_one v /\\ pr n (pr a (pr mz u)) e. lp_table)" (lm_rt u k) (1 u . k))
				(XPure "lfcActs" (w k) (lm_rt (lm_one (la_pure w)) (pr lm_kRun k)) #false (lm_rt (lm_one w) k) (1 (2 w 0 . 0) . k))
				(XBind "lfcActs" (m f k) (lm_rt (lm_one (la_bind m f)) (pr lm_kRun k)) #false (lm_rt (lm_one m) (pr lm_kRun (pr (lm_kThen f) k))) (1 (2 m 0 . 0) (6 . 0) (7 . f) . k))))
		(define (when-of r) (if (list-ref r 4) (list-ref r 4) "mz = mz"))
		# NAME: S has the form of the row, and what it needs
		(define F
			(fold (λ (u r) (add-def u (is-look r) (list '(S class) (cons 'dummy (append (caddr r) '(set)))) (exist (caddr r) (str "(S = " (show (cadddr r)) " /\\ " (when-of r) ")"))))
				F rows))
		(define F
			(fold
				(λ (u r)
					(add-theorem u (named "lfzTo" (car r)) (sets (append (caddr r) '(s t))) (str "(s = " (show (cadddr r)) " /\\ " (when-of r) ") /\\ t = " (show (list-ref r 5)) " -> " (cadr r) " s t")
						'(:steps (by decide lm_binds lm_isList (sets lfcRecSet) (same lfcListC lfrBindsC)))))
				F (remove (λ (r) (eq? (car r) 'APrim)) rows)))
		(define F (add-theorem F 'lfzSomeOne '((u v set)) #"u = lm_one v /\ u = mz -> mz = u1" '(:steps (by decide))))
		(theorem F lfzToAPrim ((n a v u k s t set)) #"(s = lm_ap (lm_prim n) a k /\ (u = lm_one v /\ pr n (pr a (pr mz u)) e. lp_table)) /\ t = lm_rt u k -> lfcCalls s t"
			`(!! xPut n1 (! xSetS n) (!! xPut a1 (! xSetS a) (!! xPut u1 (! xSetS u) (!! xPut k1 (! xSetS k)
				(iand (iand ,(tr (fst (fst (up 4))) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,(sym (at 4 1))) (sylc xPairEq ,(sym (at 4 2)) ,(sym (at 4 4))))))
						(sylc xElL (sylc xPairEq ,(sym (at 4 1)) (sylc xPairEq ,(sym (at 4 2)) (sylc xPairEq ,refl ,(sym (at 4 3))))) ,(snd (snd (fst (up 4))))))
					(iand (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfzSomeOne (iand ,(fst (snd (fst (up 5)))) ,(tr (sym (at 5 3)) 'anr))))))
						,(tr (snd (up 4)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4))))))))))))
		# a step of a kind is one of the machine
		(define machine
			'(("lm_evStep" lfzMoveEv (orld (orld (iand anl (orld (orld anr)))))) ("lm_rtStep" lfzMoveRt (orld (orld (iand anl (orld (orrd anr)))))) ("lm_apStep" lfzMoveAp (orld (orld (iand anl (orrd anr)))))
				("lfcCalls" lfzMoveCalls (orld (orrd lfcToPrim))) ("lfcActs" lfzMoveActs (orrd (orld lfcToRun)))))
		(define F (fold (λ (u m) (add-theorem u (cadr m) '((e s t set)) (str "e = mz /\\ " (car m) " s t -> lm_go lp_table mz s e t") (caddr m))) F machine))
		(theorem F lfzOwn ((bound t set) (s set)) #"(~ lf_early s /\ lfcMoves s t) /\ ~ t = mz -> lfzSteps s"
			'(Lsyl (!! lfzStepsIn t) (anim1 lfpFreeOf)))
		(define F (fold (λ (u m) (add-theorem u (named (symbol->string (cadr m)) "On") '((s t set)) (str "t = mz /\\ " (car m) " s t -> mz = u1") '(:steps (by decide lm_binds lm_isList)))) F machine))
		(define (machine-of r) (cadr (assoc (cadr r) machine equal?)))
		(define F
			(fold
				(λ (u r)
					(let ((of (machine-of r)) (step `(Lsyl ,(named "lfzTo" (car r)) (iand ,(at 2 1) anr))))
						(add-theorem u (named "lfzGo" (car r)) '((s set)) (str "~ lf_early s /\\ " (is-look r) " s -> lfzSteps s")
							(open 'anr
								(list (caddr r)
									`(!! opsUse t1 (La1i ,(tset (list-ref r 6)))
										(Lsyl (!! lfzOwn t1) (iand (iand ,(fst (up 2)) (!! xPut e ,(num-set 0) (iand anr (Lsyl ,of (iand anr ,(downs 1 step))))))
											(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl ,(named (symbol->string of) "On") (iand anr ,(downs 1 step))))))))))))))
				F rows))

		# -- A state that is early looks at what is a suspension or has it back
		(def F local lfzIsWake ((S class) (dummy e g k set)) wff #"E. e E. g E. k S = lm_rt (lm_one (lf_sus e g)) k")
		(theorem F lfzOnWake ((s set)) #"lfzIsWake s -> lfzSteps s"
			(open 'Lid
				(list '(e g k)
					`(!! opsUse t1 (La1i ,(tset '(0 e g . k)))
						(Lsyl (!! lfzLazy t1) (iand (orld (orld (orrd ,(ex '(e g k) `(iand ,(at 2 1) anr))))) (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfzIsOn (iand ,(at 2 1) anr)))))))))))
		(define F
			(fold (λ (u r) (add-theorem u (named "lfzEarly" (car r)) '((s set)) (str (cadr r) " s -> " (caddr r) " s") '(:steps (by decide lf_holds (same lfcHoldsC)))))
				F '((Tests "lfcTests" "lfzIsWake") (Takes "lfcTakes" "lfzIsArgs") (Does "lfcDoes" "lfzIsTakes"))))
		(theorem F lfzEarlies ((s set)) #"lfcTests s \/ lfcTakes s \/ lfcDoes s -> lfzSteps s"
			(cases* 'Lid (cases* 'anr '(Lsyl lfzOnWake (Lsyl lfzEarlyTests anr)) '(Lsyl lfzOnArgs (Lsyl lfzEarlyTakes anr))) '(Lsyl lfzOnTakes (Lsyl lfzEarlyDoes anr))))
		(theorem F lfzEarly ((s set)) #"lf_early s -> lfzSteps s" 'lfzEarlies)

		# -- What the eager state tells of the form of the other
		(define (either ss) (if (null? (cdr ss)) (car ss) (str "(" (car ss) " \\/ " (either (cdr ss)) ")")))
		(def F local lfzFound ((X G class) (dummy b set)) wff #"E. b pr X b e. G")
		(theorem F lfzLook ((g h x a set)) (str (same 1 'g 'h) " /\\ pr x a e. h -> lfzFound x g") (open 'lfrLookupR (list '(b) (ex '(b) (fst 'anr)))))
		(theorem F lfzBoundRec ((q a r g h b set)) (str "lm_binds q a (lm_recEnv r g) h /\\ (" (same 0 'b 'a) " /\\ " (tidy 7 'b) ") -> lfzFits q b")
			`(!! opsUse e (La1i (lfcRecSet xSetS xSetS)) (Lsyl lfzBindOf (iand (mpbird (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand anr ,refl))) ,(fst 'anl)) ,(snd 'anl)))))
		(theorem F lfzCallableC ((N A M B class)) #"N = M /\ A = B -> (lfzCallable N A <-> lfzCallable M B)" (proof (by congr)))
		(def F local lfzIsTest ((S class) (dummy v b c g k set)) wff #"E. v E. b E. c E. g E. k S = lm_rt (lm_one v) (pr (lm_kIf b c g) k)")
		(def F local lfzIsClo ((S class) (dummy q b r g a k set)) wff #"E. q E. b E. r E. g E. a E. k (S = lm_ap (lm_clo q b r g) a k /\ lfzFits q a)")
		(def F local lfzIsApply ((S class) (dummy f a k set)) wff #"E. f E. a E. k (S = lm_ap lm_apply (lp_two f a) k /\ lfzListed a)")
		(def F local lfzIsPrim ((S class) (dummy n a k set)) wff #"E. n E. a E. k (S = lm_ap (lm_prim n) a k /\ lfzCallable n a)")
		# the same as the 3 looks where the suspension itself is seen
		(def F local lfzIsGiven ((S class) (dummy v k set)) wff #"E. v E. k (S = lm_rt (lm_one v) k /\ lfwSus v)")
		(def F local lfzIsHead ((S class) (dummy f a k set)) wff #"E. f E. a E. k (S = lm_ap f a k /\ lfwSus f)")
		(def F local lfzIsInner ((S class) (dummy n v k set)) wff #"E. n E. v E. k (S = lm_rt (lm_one (lp_typed n v)) (pr lm_kRun k) /\ lfwSus v)")
		(define F
			(fold
				(λ (u r)
					(let ((u (add-theorem u (named "lfzSee" (cadr r)) '((s set)) (str "lfzIs" (car r) " s -> lfzIs" (cadr r) " s") '(:steps (by decide)))))
						(add-theorem u (named "lfzOn" (car r)) '((s set)) (str "lfzIs" (car r) " s -> lfzSteps s") `(Lsyl ,(named "lfzOn" (cadr r)) ,(named "lfzSee" (cadr r))))))
				F '((Given Wake) (Head Fun) (Inner In))))
		(define F
			(fold
				(λ (u r)
					(lets ((ns (cadr r)) (form (caddr r)) (is (named "lfz" (car r) "Is")) (no (named "lfz" (car r) "No"))
							(u (add-theorem u is (sets (append ns '(x))) (str "lfwSus x /\\ x = " (show form) " -> mz = u1") '(:steps (by decide))))
							(u (add-theorem u no (sets ns) (str "lfwSus " (show form) " -> mz = u1") `(!! opsUse x (La1i ,(tset (cadddr r))) (Lsyl ,is (iand (mpbird (Lsyl lfySusC anr) anl) anr))))))
						(add-lifted u (named "lfzNo" (car r)) no ns (λ (on) (str "lfwSus " (show (let loop ((t form)) (if (pair? t) (map loop t) (on t)))))) (λ (on) "mz = u1"))))
				F '((Pair (a b) (lm_pair a b) (2 a . b)) (Sym (a) (lp_sym a) (10 . a)))))
		(define groups
			'(("lm_evStep" lfzEvs (Var Const Lam Rec If Call End Arg Seq)) ("lm_rtStep" lfzRts (Given RCall Test RArg RRest RRecv RSeq RThen)) ("lm_apStep" lfzAps (Head Clo AValues ACwv Apply))
				("lfwCalls" lfzCalls (Head Prim)) ("lfcActs" lfzActs (Given Inner XPure XBind))))
		(define F
			(fold
				(λ (u g)
					(add-from-eager u (cadr g) '((s z w set)) (str "(" (same 6 's 'z) " /\\ " (tidy 8 's) ") /\\ " (car g) " z w -> " (either (map (λ (n) (str "lfzIs" n " s")) (caddr g))))
						'lm_binds 'lm_isList 'lfzFits 'lfzListed 'lfzCallable 'rwPure 'lfwMakes 'lfcOther '(through lfzNoPair lfzNoSym lfzBoundRec lfzLists lfzCall lfzLook lfwFromValues lfwFromCwv lfwFromApply lfwFromSym) '(same lfySusC lfcListC lfrBindsC lfzFitsC lfzCallableC)))
				F groups))

		# -- And that it has a step
		(define (goes n) (λ (p) `(Lsyl ,(named "lfzGo" n) (iand ,(fst p) ,(snd p)))))
		(theorem F lfzGoTest ((s set)) #"~ lf_early s /\ lfzIsTest s -> lfzSteps s"
			(open 'anr
				(list '(v b c g k)
					(cases* '(La1i (! em #"v = lm_false"))
						`(Lsyl lfzGoRNo (iand ,(fst (up 2)) ,(ex '(v b c g k) `(iand ,(at 2 1) anr))))
						`(Lsyl lfzGoRYes (iand ,(fst (up 2)) ,(ex '(v b c g k) `(iand ,(at 2 1) anr))))))))
		(theorem F lfzGoClo ((s set)) #"~ lf_early s /\ lfzIsClo s -> lfzSteps s"
			(open 'anr
				(list '(q b r g a k)
					`(!! opsUse e (La1i (lfcRecSet xSetS xSetS))
						,(open `(Lsyl (!! eal e) ,(snd (at 2 1)))
							(list '(h)
								`(Lsyl lfzGoAClo (iand ,(fst (up 3)) ,(ex '(q b r g a h k) `(iand ,(fst (at 3 1)) (mpbid (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand ,(at 2 1) ,refl))) anr)))))))))))
		(theorem F lfzGoApply ((s set)) #"~ lf_early s /\ lfzIsApply s -> lfzSteps s"
			(open 'anr
				(list '(f a k)
					(cases* '(Lsyl anr anr)
						`(Lsyl lfzGoAList (iand ,(fst (up 2)) ,(ex '(f a k) `(iand ,(fst (at 2 1)) anr))))
						`(Lsyl lfzOnLast ,(ex '(f k a) `(iand ,(fst (at 2 1)) anr)))))))
		(theorem F lfzPureC ((N A V M B W class)) #"N = M /\ (A = B /\ V = W) -> (lp_pure N A V <-> lp_pure M B W)" (proof (by congr)))
		(theorem F lfzPurely ((n a v set)) #"rwPure n a v -> lp_pure n a v" 'Lid)
		(define F
			(add-theorem F 'lfzRowIs '((n a v u y set)) #"lp_pure n a v /\ (u = lm_one v /\ y = pr a (pr mz u)) -> rwRow n y" '(:steps (by decide lp_pure (same lfzPureC)))))
		(theorem F lfzRow ((n a v u set)) #"rwPure n a v /\ u = lm_one v -> pr n (pr a (pr mz u)) e. lp_table"
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP ,(num-set 0) xSetS)))
				(sylc xElL (sylc xPairEq ,refl anr) (Lsyl (bi1i xEdge) (Lsyl (bi2i rwRowAt) (Lsyl lfzRowIs (iand (Lsyl lfzPurely ,(fst 'anl)) (iand ,(snd 'anl) anr))))))))
		(theorem F lfzGoHas ((bound n a k set) (s set)) #"(~ lf_early s /\ s = lm_ap (lm_prim n) a k) /\ lfzHas n a -> lfzSteps s"
			(open 'anr
				(list '(v)
					`(!! opsUse u (La1i ,(tset '(2 v 0 . 0)))
						(Lsyl lfzGoAPrim (iand ,(fst (fst (up 2))) ,(ex '(n a v u k) `(iand ,(snd (fst (up 2))) (iand anr (Lsyl lfzRow (iand ,(at 2 1) anr)))))))))))
		(theorem F lfzGoList ((bound k set) (s n a set)) #"s = lm_ap (lm_prim n) a k /\ lfzOnList n a -> lfzIsOctets s"
			(open 'anr
				(list '(l) (ex '(k l) `(iand ,(tr (fst (up 1)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl ,(fst 'anr)) (sylc xPairEq ,(fst (snd 'anr)) ,refl)))) ,(snd (snd 'anr)))))))
		(theorem F lfzGoPrim ((s set)) #"~ lf_early s /\ lfzIsPrim s -> lfzSteps s"
			(open 'anr
				(list '(n a k)
					(cases* '(Lsyl anr anr)
						`(Lsyl (!! lfzGoHas n a k) (iand (iand ,(fst (up 2)) ,(fst (at 2 1))) anr))
						(cases* 'anr
							`(Lsyl lfzOnArgs ,(ex '(n k a) `(iand ,(fst (at 3 1)) anr)))
							`(Lsyl lfzOnOctets (Lsyl (!! lfzGoList k) (iand ,(fst (at 3 1)) anr))))))))
		(define F
			(fold
				(λ (u g)
					(add-theorem u (named (symbol->string (cadr g)) "Go") '((s z w set)) (str "(~ lf_early s /\\ (" (same 6 's 'z) " /\\ " (tidy 8 's) ")) /\\ " (car g) " z w -> lfzSteps s")
						`(Lmpd (Lsyl ,(cadr g) (iand ,(snd 'anl) anr))
							,(let loop ((ns (caddr g)))
								(let ((leaf (λ (p) (if (memq (car ns) '(Given Head Inner)) `(exp (Lsyl ,(named "lfzOn" (car ns)) anr)) `(exp (Lsyl ,(named "lfzGo" (car ns)) (iand ,(fst (fst 'anl)) anr)))))))
									(if (null? (cdr ns)) (leaf 0) `(eord ,(leaf 0) ,(loop (cdr ns)))))))))
				F groups))
		(theorem F lfzGoes ((s z w set)) (str "(" (same 6 's 'z) " /\\ " (tidy 8 's) ") /\\ iterEdge z w lfmEager -> lfzSteps s")
			(cases* '(La1i (! em (lf_early s)))
				'(Lsyl lfzEarly anr)
				(let ((go (λ (name d) `(Lsyl ,name (iand (iand ,(at (+ d 1) 1) ,(fst (up (+ d 1)))) anr)))))
					(cases* `(Lsyl lfwKinds (Lsyl (bi1i lfmEagerAt) ,(snd (up 1))))
						(cases* 'anr (cases* 'anr (go 'lfzEvsGo 3) (go 'lfzRtsGo 3)) (go 'lfzApsGo 2))
						(cases* 'anr (go 'lfzCallsGo 2) (go 'lfzActsGo 2))))))

		# -- Where a state looks at R, it may go on with each value V there
		(def F local lfzPutIn ((S V L class) (dummy m set)) wff #"E. m lf_inList S V L m")
		(def F local lfzAny ((S L class) (dummy v set)) wff #"A. v lfzPutIn S v L")
		(theorem F lfzPutInC ((S V L A B C class)) #"S = A /\ (V = B /\ L = C) -> (lfzPutIn S V L <-> lfzPutIn A B C)" (proof (by congr)))
		(theorem F lfzAnyC ((S L A C class)) #"S = A /\ L = C -> (lfzAny S L <-> lfzAny A C)" (proof (by congr)))
		(theorem F lfzAnyUse ((s l v set)) #"lfzAny s l -> lfzPutIn s v l"
			(inst '(v1) '(v) 'Lid (λ (p) `(mpbid (Lsyl lfzPutInC (iand ,refl (iand anr ,refl))) ,p))))
		(theorem F lfzAnySelf ((s set)) #"mz = mz -> lfzAny s s"
			`(!! iald v (!! xPut m1 (! xSetS v) (mpbird (Lsyl lfwInC (iand (iand ,refl ,refl) (iand ,refl anr))) (La1i lfzInSelf)))))
		(theorem F lfzAnyHead ((s l set)) #"mz = mz -> lfzAny s (lm_pair s l)"
			`(!! iald v (!! xPut m1 ,(tset '(2 v . l)) (mpbird (Lsyl lfwInC (iand (iand ,refl ,refl) (iand ,refl anr))) (La1i lfwInHead)))))
		(theorem F lfzAnyTail ((s a l set)) #"lfzAny s l -> lfzAny s (lm_pair a l)"
			`(!! iald v ,(open '(Lsyl (! lfzAnyUse _ _ v) Lid)
				(list '(m) `(!! xPut m1 ,(tset '(2 a . m)) (mpbird (Lsyl lfwInC (iand (iand ,refl ,refl) (iand ,refl anr))) (Lsyl lfwInTail ,(at 2 1))))))))
		(define F (add-lifted F 'lfzMkAnySelf 'lfzAnySelf '(s) (λ (on) "mz = mz") (λ (on) (str "lfzAny " (on 's) " " (on 's)))))
		(define F (add-lifted F 'lfzMkAnyHead 'lfzAnyHead '(s l) (λ (on) "mz = mz") (λ (on) (str "lfzAny " (on 's) " (lm_pair " (on 's) " " (on 'l) ")"))))
		(define F (add-lifted F 'lfzMkAnyTail 'lfzAnyTail '(s a l) (λ (on) (str "lfzAny " (on 's) " " (on 'l))) (λ (on) (str "lfzAny " (on 's) " (lm_pair " (on 'a) " " (on 'l) ")"))))
		(define F
			(add-induction F "lfzSome" "lf_putRule" "lfePut" 'lfePutAt '(s v l m) '(lf_put s v l m) (λ (on) "mz = mz") (λ (on) (str "lfzAny " (on 's) " " (on 'l)))
				'(through lfzSomeBy) '(back lfzMkAnySelf lfzMkAnyHead lfzMkAnyTail) '(same lfzAnyC)))
		(theorem F lfzAnyOf ((s v l m set)) #"lf_inList s v l m -> lfzAny s l" '(Lsyl lfzSomeOf (iand Lid (La1i mEqId))))
		(define looks-at (cons `(Octet (n k) (lm_ap (lm_prim n) (lm_one (lp_typed ln_utf8 _)) k) (2 (6 . n) (2 (11 ,(letters "utf8") . _) 0 . 0) . k) #false) looks))
		(define F
			(fold
				(λ (u r)
					(lets ((names (cadr r)) (form (caddr r)) (listed? (list-ref r 4)))
						(add-def u (named "lfzAims" (car r)) (list '(R S class) (cons 'dummy (append names '(l set))))
							(if listed? (exist (append names '(l)) (str "(S = " (show (fill form 'l)) " /\\ lfzAny R l)")) (exist names (str "S = " (show (fill form 'R))))))))
				F looks-at))
		(def F local lfzLooked ((R V S class) (dummy u set)) wff #"E. u lf_looks R V S u")
		(define F
			(fold
				(λ (u r)
					(lets ((n (λ (s) (named s (car r)))) (names (cadr r)) (form (caddr r)) (tuple (list-ref r 3)) (listed? (list-ref r 4))
							(u
								(add-theorem u (n "lfzWith") (sets (append names (append (if listed? '(l m) '()) '(r v s u))))
									(str (if listed? "lf_inList r v l m" "mz = mz") " /\\ (s = " (show (fill form (if listed? 'l 'r))) " /\\ u = " (show (fill form (if listed? 'm 'v))) ") -> lf_looks r v s u")
									'(:steps (by decide lf_inList (same lfzInC))))))
						(add-theorem u (n "lfzMay") '((r v s set)) (str (n "lfzAims") " r s -> lfzLooked r v s")
							(open 'Lid
								(list (append names (if listed? '(l) '()))
									(if listed?
										(open '(Lsyl (! lfzAnyUse _ _ v) (Lsyl anr anr))
											(list '(m) `(!! xPut u ,(tset (fill tuple 'm)) (Lsyl ,(n "lfzWith") (iand ,(at 2 1) (iand ,(fst (at 3 1)) anr))))))
										`(!! xPut u ,(tset (fill tuple 'v)) (Lsyl ,(n "lfzWith") (iand (La1i mEqId) (iand ,(at 2 1) anr))))))))))
				F looks-at))
		(define F
			(add-theorem F 'lfzAims '((r w s u set)) (str "lf_looks r w s u -> " (either (map (λ (r) (str (named "lfzAims" (car r)) " r s")) looks-at)))
				'(:steps (by decide lf_inList lfzAny (through lfzAnyOf) (same lfzInC lfzAnyC)))))
		(theorem F lfzLooksOn ((r w v s u set)) #"lf_looks r w s u -> lfzLooked r v s"
			`(Lsyl ,(let loop ((l looks-at)) (let ((may (named "lfzMay" (caar l)))) (if (null? (cdr l)) may `(eor ,may ,(loop (cdr l)))))) lfzAims))
	))
