# The blocks `run` and `carry-out`: what the runner does with a value
(define-library (frontend lisp lower proof carry)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word run-let enter set-of-body word-of)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof makes) run-make body-of has)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof tests) stores lit-nat put const-let bits-let branch eq-op runtime-of)
		(prefix (only (frontend lisp lower proof tests) F) frontend/lisp/lower/proof/tests:)
		(prefix (only (frontend lisp lower proof acts) F) frontend/lisp/lower/proof/acts:)
		(prefix (only (frontend lisp lower proof symbols) F) frontend/lisp/lower/proof/symbols:)
		(prefix (only (frontend lisp lower proof bound) F) frontend/lisp/lower/proof/bound:))
	(export F slot-let load-let test-let lift)
	(begin
		(define F (unit "frontend/lisp/lower/proof/carry"))
		(import-unit F frontend/lisp/lower/proof/tests:F)
		(import-unit F frontend/lisp/lower/proof/acts:F)
		(import-unit F frontend/lisp/lower/proof/symbols:F)
		(import-unit F frontend/lisp/lower/proof/bound:F)
		(define V 'xSetS)
		(define any (cons ANY `(La1i ,V)))
		(define two31 (expt 2 31))
		(define (lift n p) (if (= n 0) p `(Lsyl ,p ,(up n))))
		(define (deeper p) `(Lsyl ,p anl))

		# -- The parts of the action

		(theorem F lzValueSame ((Y C H X V U class)) #"V = U -> (lz_rep Y C H X V <-> lz_rep Y C H X U)" (proof (by congr)))
		(theorem F lzActionPair ((v set) (bound a b set)) #"lz_aPair v -> E. a E. b v = lm_pair a b" 'Lid)
		(theorem F lzTypedParts ((v set) (bound a b set)) #"lz_aTyped v -> E. a E. b v = lp_typed a b" 'Lid)
		(theorem F lzPairLiteral () #"Tb1 u40000000 = pAdd u80000000 (pAdd (pMul u10 mz) u1)" (proof (by lia)))
		(theorem F lzTypedWord () #"Tb1 (Tb1 (Tb1 u10000000)) = pAdd u80000000 (pAdd (pMul u10 mz) (Tb1 (Tb1 u1)))" (proof (by lia)))
		(define (literal num) `(ibid (exp (mpbid anl (mEqTrd anr (La1i ,num)))) (exp (mEqTrd (mpbird anl anr) (opsSym (La1i ,num))))))
		(theorem F lzPairIff ((W class) (Q wff)) #"(W = lz_isPair <-> Q) -> (W = Tb1 u40000000 <-> Q)" (literal 'lzPairLiteral))
		(theorem F lzTypedIff ((W class) (Q wff)) #"(W = lz_isTyped <-> Q) -> (W = Tb1 (Tb1 (Tb1 u10000000)) <-> Q)" (literal 'lzTypedWord))

		(define row "pr n (pr a (pr e w)) e. O")
		(define rows (str "E. e E. w " row))
		(def F lz_ofOne ((O class) (dummy n a e w x set)) wff (str "A. n A. a A. e A. w (" row " -> E. x a = lm_one x)"))
		(theorem F lzRowOneC ((O class) (n a e w n1 a1 e1 w1 set) (bound x set))
			(str "n = n1 /\\ (a = a1 /\\ (e = e1 /\\ w = w1)) -> ((" row " -> E. x a = lm_one x) <-> (pr n1 (pr a1 (pr e1 w1)) e. O -> E. x a1 = lm_one x))") (proof (by congr)))
		(theorem F lzRowOneE ((O class) (bound n a e w x set)) (str "lz_ofOne O -> A. n A. a A. e A. w (" row " -> E. x a = lm_one x)") 'Lid)
		(theorem F lzRowOneAt ((O class) (n1 a1 e1 w1 set) (bound n a e w x set)) #"lz_ofOne O -> pr n1 (pr a1 (pr e1 w1)) e. O -> E. x a1 = lm_one x"
			(wits `((n ,V) (a ,V) (e ,V) (w ,V)) `(mpbid ,(at-all 4 'lzRowOneC 1 2 3 4) ,(all-of '(n a e w) `(Lsyl (!! lzRowOneE n a e w x) ,(up 4))))))
		(theorem F lzManyNot ((a u r x set)) #"(a = lm_pair u r /\ ~ r = lm_nil) /\ a = lm_one x -> mz = u1" '(:steps (by decide)))
		(theorem F lzNoPairNot ((a x set)) #"~ lz_aPair a /\ a = lm_one x -> mz = u1" '(:steps (by decide)))
		(define (no-row not)
			`(mtd (La1i ,(ne 0 1)) ,(case-ex '(e w) (uses '(x) `(Lmpd anr (Lsyl (!! lzRowOneAt n2 a2 e2 w2 x) ,(fst (up 1)))) `(Lsyl ,not (iand ,(snd (up 2)) anr))))))
		(theorem F lzMany ((O class) (n a u r set) (bound e w x n2 a2 e2 w2 set)) (str #"lz_ofOne O /\ (a = lm_pair u r /\ ~ r = lm_nil) -> ~ " rows) (no-row 'lzManyNot))
		(theorem F lzUnpaired ((O class) (n a set) (bound e w x n2 a2 e2 w2 set)) (str #"lz_ofOne O /\ ~ lz_aPair a -> ~ " rows) (no-row 'lzNoPairNot))
		(theorem F lzActionC ((n m x class)) #"n = m -> lp_typed n x = lp_typed m x" (proof (by congr)))
		(theorem F lzInnerC ((n x y class)) #"x = y -> lp_typed n y = lp_typed n x" (proof (by congr)))
		(theorem F lzFailPair ((A O W class) (s v c n a b set) (bound x set))
			#"(lz_running s v c /\ v = lp_typed n (lm_pair a b)) /\ (~ n = ln_pure /\ (~ n = ln_bind /\ ~ n = ln_op)) -> lz_mayFail (ll_step A O W) s"
			`(!! opsUse x (La1i ,(pS (num 2) V V)) (Lsyl lz_failNamed (iand (iand ,(fst (fst (up 1))) (mEqTrd ,(snd (fst (up 1))) (Lsyl lzInnerC anr)))
				(iand ,(fst (snd (up 1))) (orrd ,(snd (snd (up 1)))))))))
		(theorem F lzOpIs ((v n a b u r set)) #"((v = lp_typed n (lm_pair a b) /\ n = ln_op) /\ b = lm_pair u r) /\ r = lm_nil -> v = la_op a (lm_one u)"
			'(:steps (by decide ln_op)))
		(theorem F lzThenC ((v k K class)) #"k = K -> lm_rt (lm_one v) (pr lm_kRun K) = lm_rt (lm_one v) (pr lm_kRun k)" (proof (by congr)))
		(theorem F lzMayStopAt ((M S class) (s set)) #"s = S -> (lz_mayStop M s <-> lz_mayStop M S)" (proof (by congr)))
		(define KRUN (pS (num 6) (num 0)))
		(define waiting (pS (pS (num 7) V) V))
		(define bound-to (pS (num 1) (pS (num 2) V (num 0) (num 0)) (pS KRUN waiting)))
		(theorem F lzThenStops ((A O W class) (a b c set) (bound s k set)) #"T. -> lz_mayStop (ll_step A O W) (lm_rt (lm_one a) (pr lm_kRun (pr (lm_kThen b) c)))"
			(wits `((s ,bound-to) (k ,waiting)) `(mpbid (Lsyl lzMayStopAt ,(at 2 1)) (Lsyl lz_runStops (mEqTrd ,(at 2 1) (Lsyl lzThenC anr))))))

		# -- The ops, at depth D in the environment ENV D

		(define (order world) `(Lsyl anl (Lsyl lzWorldE ,world)))
		# the let K of a slot, whose object NAME and what it stands for are by IN, the new fact D + 1
		(define (slot-let k d name i world in env go)
			(let ((f (caddr k)) (d (+ d 1)))
				(uses (list name) in
					(run-let k ANY
						`(Lsyl (lz_opSlot ,(num (cadr f)) ,(num (caddr f)) ,(num i))
							(iand (iand ,(stores d) ,(order (world d))) (iand (iand ,(look (env d) (cadr f)) ,(look (env d) (caddr f))) ,(fst 'anr))))
						(go (cadddr k) (put (cadr k) (pS ANY V) env) d)))))
		# the let K of the word NAME of the object with a value by REP, the new fact D + 1
		(define (load-let k d name world rep env go)
			(let ((f (caddr k)) (d1 (+ d 1)))
				(uses (list name) `(Lsyl (!! lz_hasWord ,name) ,rep)
					(run-let k BV64
						`(Lsyl (lz_opWord ,(num (caddr f)) ,(num (cadddr f)) ,V)
							(iand (iand ,(stores d1) ,(order (world d1))) (iand (iand ,(look (env d1) (caddr f)) ,(look (env d1) (cadddr f))) anr)))
						(go (cadddr k) (λ (d) (put-word (cadr k) `(Lsyl lz_wordNat ,(at d d1)) (env d))) d1)))))
		# the constant N, the test whether the word at R is N, and the branch by it: IFF at a depth says what the word tells. GO gets
		# what is known, at a depth
		(define (test-let k d n r nat iff env go)
			(const-let k d 64 n env (λ (k env)
				(bits-let k d (eq-op 64 r (- (cadr k) 1) nat (λ (_) (lit-nat n))) env (λ (k yes? env d0)
					(branch k yes? env d0 (λ (k)
						(go k yes? env d0
							(λ (d) (lift (- d d0) (if yes? `(mpbid ,(iff d0) anr) `(mtd anr (exp (mpbird ,(deeper (iff d0)) anr))))))))))))))
		(define (part . path) (λ (d) (apply pth `((Lsyl is ,(up d)) ,@path))))
		(define ready (part 'anl 'anl 'anl))
		(define linked (part 'anl 'anl 'anr 'anl))
		(define of-one (part 'anl 'anl 'anr 'anr))
		(define world (part 'anr 'anl 'anl))
		(define (once d) `(Lsyl anl ,(order (world d))))
		(define (names-of d) (fst (snd (linked d))))
		(define (runtime d) (runtime-of (ready d)))
		# OBJ proves the value and the word of an object
		(define (named-by rule obj) (λ (d) `(Lsyl ,rule (iand ,(names-of d) (iand ,(once d) ,(obj d))))))
		(define (kind-by lit rule obj) (λ (d) (let ((p `(Lsyl ,rule (iand ,(once d) ,(obj d))))) (if lit `(Lsyl ,lit ,p) p))))
		(define (stops d state may) (snd `(Lsyl (!! lzReadyStop s1 ,state) (iand ,(ready d) ,may))))
		(define (fails rule at env d may) (all-of '(g) `(Lsyl (,rule ,V ,(num at) ,V) (iand (iand ,(ready d) (iand ,may ,(world d))) ,(look (env d) at)))))
		(define (goes-on state d step go) `(Lsyl (lz_goesOn ,V ,state) (iand (iand ,(fst `(Lsyl lz_readyHas ,(ready d))) ,step) ,go)))
		(define (to-block n xs vals env d go) (run-to n (map num xs) (map (λ (x) (look (env d) x)) xs) vals (runtime d) (all-of '(g) go)))
		(define (block body) `(!! iald g (skr_sets ,body)))
		(define (value a) (str "(sxd_cons (pr yo_any " a ") "))
		(define (word a) (str "(sxd_cons (pr (yb_bv u40) " a ") "))
		(define goes "lz_goes U I T P Y C L H M ")
		(define (five a b c d e) (str "(sxd_from1 " a b c d e "mz)))))) "))

		# -- `carry-out`

		(theorem F pub lz_carryOut ((Q wff) (U I T P Y C L H M A O W class) (s v c z k n a b o p y t set) (bound u x w m set)
				(is #"Q -> ((lz_ready U I T P Y C L (ll_step A O W) /\ (lz_linked Y C L /\ lz_ofOne O)) /\ (lz_running s v c /\ (v = lp_typed n (lm_pair a b) /\ ~ n = ln_pure))) /\ ((lz_world U Y C L H M z /\ lz_cont Y C H k c) /\ ((lz_rep Y C H o n /\ lz_word H o t) /\ (lz_rep Y C H p a /\ lz_rep Y C H y b)))")
				(op #"Q /\ ((v = la_op a (lm_one u) /\ lz_word H p m) /\ (lz_rep Y C H x u /\ lz_word H x w)) -> lz_goes U I T P Y C L H M (sxd_from1 (sxd_cons (pr (yb_bv u40) m) (sxd_cons (pr yo_any x) (sxd_cons (pr (yb_bv u40) w) (sxd_cons (pr yo_any k) (sxd_cons (pr yo_any z) mz)))))) lzb_38 s"))
			(str "Q -> " goes (five (word "t") (value "p") (value "y") (value "k") (value "z")) "lzb_32 s")
			(with-dummies () (let*
				((running (part 'anl 'anr 'anl)) (typed (part 'anl 'anr 'anr 'anl)) (not-pure (part 'anl 'anr 'anr 'anr)) (cont (part 'anr 'anl 'anr))
					(name (part 'anr 'anr 'anl)) (first (part 'anr 'anr 'anr 'anl)) (rest (part 'anr 'anr 'anr 'anr))
					(nat-t (λ (d) `(Lsyl lz_wordNat ,(snd (name d)))))
					(env0 (λ (d) (enter (list (word-of (nat-t d)) any any any any))))
					(action (λ (d kind) `(mEqTrd ,(typed d) (Lsyl lzActionC ,kind))))
					(wrong-count (λ (env d kind no) (fails 'lz_toWrongCount 5 env d `(Lsyl (!! lz_failOp e w) (iand (iand ,(running d) ,(action d kind)) ,no)))))
					(binds (λ (k env d kind)
						(const-let k d 64 3 env (λ (k env) (const-let k d 64 8 env (λ (k env)
							(let ((e (+ d 1)))
								(run-make 'o1 'j1 k (env d) (num 3) (num 8) (list any any any any) (set-of-body (body-of 33)) (has 33 (runtime d)) (has 1 (runtime d))
									(all-of '(g) `(Lsyl lz_stopsAt ,(stops d V `(Lsyl lz_runStops ,(running d)))))
									(all-of '(g) (goes-on bound-to e `(Lsyl lz_runBind (iand ,(running e) ,(action e (kind e))))
										`(Lsyl lz_thenFrame (iand
											(iand (iand ,(runtime e) ,(fst (fst (linked e)))) ,(stops e bound-to '(La1i (ax_mp tru (!! lzThenStops s1 k1)))))
											(iand (iand ,(world e) anr) (iand ,(cont e) (iand ,(first e) ,(rest e))))))))))))))))
					(one-more (λ (k env d op?)
						(let
							((pair (λ (e) (at e d))))
							(const-let k d 64 1 env (λ (k env)
								(let ((in (λ (e) (snd `(Lsyl lz_pairAt (mpbid (Lsyl lzValueSame ,(pair e)) ,(rest e)))))))
									(slot-let k d 'q1 1 world (snd (in d)) env (λ (k env d)
										(let* ((dq d) (rep-q (λ (e) (snd (at e dq)))))
											(load-let k d 'z1 world (rep-q d) env (λ (k env d)
												(let ((dz d))
													(test-let k d 5 (- (cadr k) 1) (λ (e) `(Lsyl lz_wordNat ,(at e dz))) (kind-by #false 'lz_wordNil (λ (e) `(iand ,(rep-q e) ,(at e dz)))) env
														(λ (k yes? env d nil)
															(if yes?
																(load-let k d 'm world (first d) env (λ (k env d)
																	(let ((dm d))
																		(slot-let k d 'x 0 world (fst (in d)) env (λ (k env d)
																			(let ((dx d))
																				(load-let k d 'w world (snd (at d dx)) env (λ (k env d)
																					(to-block 38 (caddr k)
																						(list (word-of `(Lsyl lz_wordNat ,(at d dm))) any (word-of '(Lsyl lz_wordNat anr)) any any) env d
																						`(Lsyl op (iand ,(up d) (iand
																							(iand (Lsyl lzOpIs (iand (iand (iand ,(typed d) ,(op? d)) ,(pair d)) ,(nil d))) ,(at d dm))
																							(iand ,(snd (at d dx)) anr)))))))))))))
																(wrong-count env d (op? d)
																	`(Lsyl (!! lzMany e w x n2 a2 e2 w2) (iand ,(of-one d) (iand ,(pair d) ,(nil d))))))))))))))))))))
					(operates (λ (k env d op?)
						(const-let k d 64 0 env (λ (k env)
							(load-let k d 'w1 world (rest d) env (λ (k env d)
								(let ((du d))
									(test-let k d (+ two31 1) (- (cadr k) 1) (λ (e) `(Lsyl lz_wordNat ,(at e du))) (kind-by 'lzPairIff 'lz_wordPair (λ (e) `(iand ,(rest e) ,(at e du)))) env
										(λ (k yes? env d pair)
											(if yes?
												(uses '(u r) `(Lsyl (!! lzActionPair u r) ,(pair d)) (one-more k env (+ d 1) op?))
												(wrong-count env d (op? d) `(Lsyl (!! lzUnpaired e w x n2 a2 e2 w2) (iand ,(of-one d) ,(pair d)))))))))))))))
				(block (test-let (body-of 32) 1 17 1 nat-t (named-by 'lz_wordBind name) env0
					(λ (k yes? env d bind)
						(if yes? (binds k env d bind)
							(test-let k d 25 1 nat-t (named-by 'lz_wordOp name) env
								(λ (k yes? env d op?)
									(if yes? (operates k env d op?)
										(fails 'lz_toWrongArgument 5 env d
											`(Lsyl (!! lzFailPair x) (iand (iand ,(running d) ,(typed d)) (iand ,(not-pure d) (iand ,(bind d) ,(op? d))))))))))))))))

		# -- `run`

		(theorem F pub lz_runGoes ((Q wff) (U I T P Y C L H M A O W class) (s v c z r x set) (bound k n u o m y w set)
				(is #"Q -> ((lz_ready U I T P Y C L (ll_step A O W) /\ (lz_linked Y C L /\ lz_ofOne O)) /\ lz_running s v c) /\ ((lz_world U Y C L H M z /\ lz_cont Y C H r (pr lm_kRun c)) /\ lz_rep Y C H x v)")
				(op #"Q /\ ((lz_cont Y C H k c /\ v = la_op n (lm_one u)) /\ ((lz_rep Y C H o n /\ lz_word H o m) /\ (lz_rep Y C H y u /\ lz_word H y w))) -> lz_goes U I T P Y C L H M (sxd_from1 (sxd_cons (pr (yb_bv u40) m) (sxd_cons (pr yo_any y) (sxd_cons (pr (yb_bv u40) w) (sxd_cons (pr yo_any k) (sxd_cons (pr yo_any z) mz)))))) lzb_38 s"))
			#"Q -> lz_goes U I T P Y C L H M (lz_anys3 r z x) lzb_31 s"
			(with-dummies () (let*
				((running (part 'anl 'anr)) (cont (part 'anr 'anl 'anr)) (repped (part 'anr 'anr)) (env0 (λ (_) (enter (list any any any))))
					(word-at (λ (i) (λ (d) `(Lsyl lz_wordNat ,(at d i))))) (value-at (λ (i) (λ (d) (snd (at d i)))))
					(not-named (λ (env d typed why) (fails 'lz_toWrongArgument 2 env d `(Lsyl lz_failNamed (iand (iand ,(running d) ,(typed d)) ,why)))))
					# the pair in the object of the fact IY, by the fact D, and the name of the fact IN with the word of the fact IT
					(carries (λ (k env d typed not-pure i-n i-t i-y i-k)
						(let ((parts (λ (e) (snd `(Lsyl lz_pairAt (mpbid (Lsyl lzValueSame ,(at e d)) ,((value-at i-y) e)))))))
							(slot-let k d 'o 0 world (fst (parts d)) env (λ (k env d1)
								(slot-let k d1 'y2 1 world (snd (parts d1)) env (λ (k env d2)
									(to-block 32 (caddr k) (list (word-of ((word-at i-t) d2)) any any any any) env d2
										`(!! lz_carryOut u y w m
											(iand
												(iand (iand ,(ready d2) (iand ,(linked d2) ,(of-one d2)))
													(iand ,(running d2) (iand (mEqTrd ,(typed d2) (Lsyl lzInnerC (opsSym ,(at d2 d)))) ,(not-pure d2))))
												(iand (iand ,(world d2) ,((value-at i-k) d2))
													(iand (iand ,((value-at i-n) d2) ,(at d2 i-t)) (iand ,((value-at d1) d2) ,(snd 'anr)))))
											(Lsyl op (iand ,(up (+ d2 1)) (iand
												(iand ,((value-at i-k) (+ d2 1)) ,(pth 'anr 'anl 'anl))
												(iand (iand ,((value-at d1) (+ d2 1)) ,(pth 'anr 'anl 'anr)) ,(snd 'anr))))))))))))))
					(takes (λ (k env d)
						(let*
							((typed (λ (e) (at e d))) (parts (λ (e) (snd `(Lsyl lz_typedAt (mpbid (Lsyl lzValueSame ,(typed e)) ,(repped e)))))) (i-n (+ d 1)) (i-t (+ d 2)) (i-y (+ d 3)) (i-k (+ d 4)))
							(slot-let k d 'o1 0 world (fst (parts d)) env (λ (k env d)
								(load-let k d 't1 world ((value-at i-n) d) env (λ (k env d)
									(slot-let k d 'y1 1 world (snd (parts d)) env (λ (k env d)
										(slot-let k d 'k 1 world (snd `(Lsyl lz_runAt (iand ,(snd (fst (linked d))) ,(cont d)))) env (λ (k env d)
											(test-let k d 9 10 (word-at i-t) (named-by 'lz_wordPure (λ (e) `(iand ,((value-at i-n) e) ,(at e i-t)))) env
												(λ (k yes? env d pure)
													(if yes?
														(all-of '(g) (goes-on (pS (num 1) (pS (num 2) V (num 0) (num 0)) V) d
															`(Lsyl lz_runPure (iand ,(running d) (mEqTrd ,(typed d) (Lsyl lzActionC ,(pure d)))))
															(let ((args (caddr k)))
																`(Lsyl (lz_toReturn ,(num (car args)) ,(num (cadr args)) ,(num (caddr args)) ,V ,V ,V ,V ,V) (iand ,(runtime d) (iand
																	(iand ,(world d) (iand ,((value-at i-y) d) ,((value-at i-k) d)))
																	(iand (iand ,(look (env d) (car args)) ,(look (env d) (cadr args))) ,(look (env d) (caddr args)))))))))
														(load-let k d 'w2 world ((value-at i-y) d) env (λ (k env d)
															(test-let k d (+ two31 1) (- (cadr k) 1) (word-at d) (kind-by 'lzPairIff 'lz_wordPair (λ (e) `(iand ,((value-at i-y) e) ,(at e d)))) env
																(λ (k yes? env d pair)
																	(if yes?
																		(uses '(n b1) `(Lsyl (!! lzActionPair n b1) ,(pair d)) (carries k env (+ d 1) typed pure i-n i-t i-y i-k))
																		(not-named env d typed `(iand ,(pure d) (orld ,(pair d))))))))))))))))))))))))
				(block
					(let ((k (body-of 31)))
						(const-let k 1 64 0 env0 (λ (k env) (const-let k 1 64 1 env (λ (k env)
							(load-let k 1 'w1 world (repped 1) env (λ (k env d)
								(test-let k d (+ two31 7) 6 (word-at 2) (kind-by 'lzTypedIff 'lz_wordTyped (λ (e) `(iand ,(repped e) ,(at e 2)))) env
									(λ (k yes? env d typed)
										(if yes?
											(uses '(n1 q1) `(Lsyl (!! lzTypedParts n1 q1) ,(typed d)) (takes k env (+ d 1)))
											(fails 'lz_toWrongArgument 2 env d `(Lsyl lz_failUntyped (iand ,(running d) ,(typed d))))))))))))))))))
		))
