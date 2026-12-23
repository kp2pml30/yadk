# Block 25: whether the last value has a constructor and a number of fields
(define-library (frontend sx baseline proof test)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx source tac) ialds)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof exec)
		(only (frontend sx baseline proof blocks) block-of after)
		(only (frontend sx baseline proof list) MZ BIT)
		(only (frontend sx baseline proof check) put-object lit branch)
		(only (frontend sx baseline proof slots) val-set)
		(only (frontend sx baseline proof bodies) nat-type natv-of)
		(only (frontend sx baseline proof starts) code-of)
		(only (frontend sx baseline proof push) code-at body-set jump-to)
		(prefix (only (frontend sx baseline proof lengths) F) frontend/sx/baseline/proof/lengths:)
		(prefix (only (frontend sx baseline proof push) F) frontend/sx/baseline/proof/push:))
	(export F shift sub-op rule routine)
	(begin
		(define F (unit "frontend/sx/baseline/proof/test"))
		(import-unit F frontend/sx/baseline/proof/push:F)
		(import-unit F frontend/sx/baseline/proof/lengths:F)
		(define V 'xSetS)

		# What a slot has
		(theorem F skdSlotVal1 ((H X class) (v set) (bound u m o n set)) #"skd_slot H X (skd_val v) -> E. o (X = yo_ofObj o /\ skt_is H o v)"
			`(Lmpd (bi1i (!! skdSlotAt u m n)) (eord
				,(case-ex '(u m) `(!! xPut o (! xSetS m) ,(renamed `((o . anr) (v . (Lsyl anr (xInjD ,(num 1) ,V ,(num 1) ,V ,(fst (at 2 1)))))) (λ (lf rl eq)
					(rl '(and (= X (yo_ofObj o)) (skt_is H o v)) (snd (at 2 1)))))))
				,(case-ex '(n) `(sylc absurd (La1i ,(ne 1 0)) (Lsyl anl (xInjD ,(num 1) ,V ,(num 0) ,V ,(fst 'anr))))))))
		(theorem F skd_slotVal ((H X class) (v set) (bound o set)) #"skd_slot H X (skd_val v) -> E. o (X = yo_ofObj o /\ skt_is H o v)" (named '(!! skdSlotVal1 q1 q2 o q3)))
		(theorem F skdIsC ((S P A B class)) #"A = B -> (skv_is S P A <-> skv_is S P B)" (proof (by congr)))
		# The last slot has the value v
		(theorem F skd_lastVal ((H S class) (w v y set) (bound p o set))
			#"sx_ind (skd_slotsRule H S) (pr w (pr (skd_val v) y)) -> E. p E. o ((skv_is S p (yo_ofObj o) /\ skt_is H o v) /\ (w = ms p /\ sx_ind (skd_slotsRule H S) (pr p y)))"
			(named (uses '(q1 q2) `(!! skdPop q1 q2 ,val-set) `(!! xPut p (! xSetS q1)
				,(map-ex '(o) `(Lsyl (!! skd_slotVal o) ,(pth (up 1) 'anr 'anl 'anr)) (renamed `((p . ,(at 3 2))) (λ (lf rl eq)
					(rl '(and (and (skv_is S p (yo_ofObj o)) (skt_is H o v)) (and (= w (ms p)) (sx_ind (skd_slotsRule H S) (pr p y))))
						`(iand (iand (mpbid (Lsyl skdIsC ,(fst 'anr)) ,(pth (at 3 1) 'anl 'anl)) ,(snd 'anr)) ,(snd (at 3 1)))))))))))

		# The constructor t with k fields, by that of the value and its number
		(define F (congr-lemmas F '((skd_len 2 #t))))
		(def F local skd_has ((V T K class) (dummy a set)) wff #"E. a (V = pr T a /\ skd_len K a)")
		(theorem F skd_tagYes ((v t k t1 r1 l1 set) (bound a set))
			#"((v = pr t1 l1 /\ skd_len r1 l1) /\ (t1 = t /\ r1 = k)) -> E. a (v = pr t a /\ skd_len k a)"
			`(!! xPut a (! xSetS l1) ,(renamed `((a . anr) (t . (opsSym ,(pth 'anl 'anr 'anl))) (k . (opsSym ,(pth 'anl 'anr 'anr)))) (λ (lf rl eq)
				(rl '(and (= v (pr t a)) (skd_len k a)) '(Lsyl anl anl))))))
		(theorem F skdTagEq ((A B C K class)) #"A = B /\ C = K -> pAdd (pMul u100 A) C = pAdd (pMul u100 B) K" (proof (by congr)))
		(theorem F skd_tagNo ((v t k t1 r1 l1 set) (bound a set))
			#"((v = pr t1 l1 /\ skd_len r1 l1) /\ ~ pAdd (pMul u100 t1) r1 = pAdd (pMul u100 t) k) -> ~ E. a (v = pr t a /\ skd_len k a)"
			`(mtd anr ,(case-ex '(a) (note `(xInjD ,V ,V ,V ,V ,(tr2 (pth (up 1) 'anl 'anl) (fst 'anr)))
				`(Lsyl skdTagEq (iand ,(fst 'anr) (Lsyl skd_lenSame (iand
					,(renamed `((l1 . ,(snd 'anr))) (λ (lf rl eq) (lf '(skd_len r1 l1) (pth (up 2) 'anl 'anr)))) ,(snd (at 2 1))))))))))

		(theorem F skd_prev ((P W class)) #"(pNat P /\ W = ms P) /\ ~ paLT u10000000 W -> ((pNat P /\ paLT P word_mod64) /\ paLT P u10000000) /\ (pAdd P u1 = W /\ (pNat W /\ paLT W word_mod64))"
			(proof (by lia :cert (((#false ((0 -1) (1 1))) ((0 -1) (1 1))) (((0 -1)) (#false ((1 1))))))))
		(theorem F skd_dropped ((U D W class)) #"((pNat U /\ pNat D) /\ pAdd U D = W) /\ ~ paLT u10000000 W -> (paLT U word_mod64 /\ (pNat W /\ paLT W word_mod64)) /\ ~ paLT u10000000 U"
			(proof (by lia :cert ((((0 1) (1 1)) (#false ((1 1)))) ((0 1) (1 1))))))
		(theorem F skdLowN ((U N W class)) #"((pNat U /\ pNat N) /\ pAdd U N = W) /\ ~ paLT u10000000 W -> paLT N word_mod64" (proof (by lia :cert ((0 1) (1 1)))))
		# ENV in the context with N parts more
		(define (shift n env) (map (λ (e) (list (car e) `(Lsyl ,(cadr e) ,(up n)) (caddr e))) env))
		(define k25 (cadr (block-of 25)))
		# a difference: the word Z, by Z + Y = X
		(define (sub-op stores x y nat-x nat-y z x-is lt-x)
			(word-op 'skv_opSub stores x y nat-x nat-y (fst z) (snd z) `(mpbird (Lsyl skxRemC ,x-is) (Lsyl skxRemSelf (iand ,nat-x ,lt-x)))))
		(theorem F skdTest1 ((Q wff) (I T P R H M O B class) (w z v y t k i d l j x set) (bound s p o e t1 r1 s1 l1 d1 a q u set) (code #"Q -> skd_code P B T")
				(st #"Q -> skd_stack H O w z") (is #"Q -> z = pr (skd_val v) y") (tag #"Q -> i = pAdd (pMul u100 t) k /\ (pNat t /\ (pNat k /\ paLT k u100))")
				(dr #"Q -> skd_drop d z x") (yes #"Q /\ skd_has v t k -> skd_goes I T P R B l z") (no #"Q /\ ~ skd_has v t k -> skd_goes I T P R B j x"))
			#"Q -> skr_run I T P R H M (skd_env22 O w i d l j) skb_25 B"
			(let* ((d 5) (known (λ (p) `(Lsyl ,p ,(up d)))) (stores (at d 1)) (obj (fst (at d 2))) (slots (snd (at d 2))) (last (at d 3)) (sets (known '(Lsyl skd_stackSets st)))
						(room (known '(Lsyl anl (Lsyl (bi1i (!! skdStackIs s)) st)))) (prev `(Lsyl skd_prev (iand (iand (Lsyl skdSlotsNat ,(snd (snd last))) ,(fst (snd last))) ,room)))
						(np (pth prev 'anl 'anl 'anl)) (nw (pth prev 'anr 'anr 'anl)) (lw (pth prev 'anr 'anr 'anr)) (eqi (fst (known 'tag))) (nt (fst (snd (known 'tag)))) (nk (snd (snd (known 'tag))))
						(sum (λ (t k) `(sylc pAddNat (sylc pMulNat ,(lit 256) ,t) ,k))) (ni `(mpbird (Lsyl bNatCong ,eqi) ,(sum nt (fst nk))))
						(node (at d 5)) (v-is (pth node 'anl 'anl)) (nt1 (pth node 'anl 'anr 'anl)) (nr1 (pth node 'anl 'anr 'anr)) (n0 (sum nt1 (fst nr1)))
						(dropped `(Lsyl skd_dropUnder (iand ,(known 'dr) ,slots))) (nd (fst dropped)) (len `(Lsyl skd_slotsLen ,(snd (snd node))))
						(e0 (enter (list (object-of (fst sets)) (word-of nw) (word-of ni) (word-of nd) (code-of `(La1i ,V)) (code-of `(La1i ,V)))))
						(k1 (cadddr k25)) (k2 (cadddr k1)) (k3 (cadddr k2)) (k4 (cadddr k3)) (k5 (cadddr k4)) (k6 (cadddr k5))
						(e1 (put-word 7 (lit 1) e0)) (e2 (put-word 7 np e1)) (e3 (put-object 7 e2)) (e4 (put-word 8 (lit 0) e3)) (e5 (put-word 8 n0 e4)) (e6 (λ (b) (put-test 8 b e5)))
						(in (λ (n p) `(Lsyl ,p ,(up n)))) (o-set (fst sets))
						(tag-is `(Lsyl (!! skd_tagYes a) (iand (iand ,(in 1 v-is) ,(in 1 len)) (Lsyl skt_word (iand (iand ,(in 1 (pth node 'anl 'anr)) ,(in 1 (snd (known 'tag)))) (mEqTrd anr ,(in 1 eqi)))))))
						(tag-not `(Lsyl (!! skd_tagNo a) (iand (iand ,(in 1 v-is) ,(in 1 len)) (mtd anr (exp (mEqTrd anr (opsSym ,(in 2 eqi))))))))
						(under (fst (at 3 2))) (rest `(Lsyl skd_dropped (iand (iand (iand ,(fst under) ,(in 3 nd)) ,(snd under)) ,(in 3 room)))) (nu (fst under))
						(test (λ (b case go)
							`(exp ,(run-let k5 BIT (test-op 'skv_opEq (in 1 stores) (look (shift 1 e5) 8) (look (shift 1 e5) 3) (in 1 n0) (in 1 ni) case)
								(branch b k6 (look (shift 1 (e6 b)) 8) go))))))
				`(skr_sets ,(uses '(s) '(Lsyl anr (Lsyl (bi1i (!! skdStackIs s)) (Lsyl st anl)))
					(uses '(p o) `(Lsyl (!! skd_lastVal p o) ,(renamed `((z . (Lsyl is ,(up 2)))) (λ (lf rl eq) (lf '(sx_ind (skd_slotsRule H s) (pr w z)) (snd 'anr)))))
						(uses '(e) `(Lsyl (bi1i (!! sktIsHas e)) ,(snd (fst 'anr)))
							(uses '(t1 r1 s1 l1 d1) '(Lsyl (!! skt_open t1 r1 s1 l1 d1) anr)
								(run-let k25 BV64 (const-op stores 1)
									(run-let k1 BV64 (sub-op stores (look e1 2) (look e1 7) nw (lit 1) (pth prev 'anl 'anl) (pth prev 'anr 'anl) lw)
										(run-let k2 ANY `(Lsyl (skv_opReadSlot ,(num 1) ,(num 7)) (iand ,stores (iand (iand ,(look e2 1) ,obj)
												(iand (iand ,(look e2 7) ,(pth prev 'anl 'anr)) (iand (La1i ,V) ,(fst (fst last)))))))
											(run-let k3 BV64 (const-op stores 0)
												(run-let k4 BV64 `(Lsyl (skv_opReadOctets ,(num 7) ,(num 8) ,(num 8) ,(num 64) skv64)
														(iand ,stores (iand (iand (iand ,(look e4 7) ,(pth node 'anr 'anl 'anl)) (iand ,(look e4 8) ,(pth node 'anr 'anl 'anr))) (iand (La1i ,MZ) (Lsyl abpD_natSet ,n0)))))
													`(casesd
														,(test 1 `(orld (iand anr ,refl)) (uses '(q) `(Lsyl (!! skdGoesFrom q) (Lsyl yes (iand ,(up (+ d 1)) ,tag-is)))
															(jump-to 5 (shift 2 (e6 1)) (in 2 o-set) (in 2 nw) (look (shift 2 (e6 1)) 5) (fst 'anr)
																`(iand ,(snd 'anr) (iand ,(in 2 (known 'st)) (iand ,(in 2 o-set) ,(in 2 nw)))))))
														,(test 0 `(orrd (iand anr ,refl)) (uses '(u) `(Lsyl (bi1i (!! skdUnderAt u)) ,(in 1 (snd dropped)))
															(uses '(q) `(Lsyl (!! skdGoesFrom q) (Lsyl no (iand ,(up (+ d 2)) ,(in 1 tag-not))))
																(let* ((e7 (shift 3 (e6 0))) (e8 (put-word 2 nu e7)))
																	(run-let (cadddr k6) BV64 (sub-op (in 3 stores) (look e7 2) (look e7 4) (in 3 nw) (in 3 nd) `(iand ,nu ,(pth rest 'anl 'anl)) (snd under) (in 3 lw))
																		(jump-to 6 e8 (in 3 o-set) nu (look e8 6) (fst 'anr)
																			`(iand ,(snd 'anr) (iand (Lsyl skd_stackI (iand ,(snd rest) (iand ,(in 3 obj) ,(snd (at 3 2))))) (iand ,(in 3 o-set) ,nu))))))))))))))))))))))
		(theorem F skd_run25 ((Q wff) (I T P R H M O B class) (w z v y t k i d l j x set) (code #"Q -> skd_code P B T")
				(st #"Q -> skd_stack H O w z") (is #"Q -> z = pr (skd_val v) y") (tag #"Q -> i = pAdd (pMul u100 t) k /\ (pNat t /\ (pNat k /\ paLT k u100))")
				(dr #"Q -> skd_drop d z x") (yes #"Q /\ skd_has v t k -> skd_goes I T P R B l z") (no #"Q /\ ~ skd_has v t k -> skd_goes I T P R B j x"))
			#"Q -> skr_run I T P R H M (skd_env22 O w i d l j) skb_25 B"
			(named '(skdTest1 code st is tag dr yes no)))

		# A literal of a rule: what `skd_into..` takes of the routine n
		(define (routine n) (list (num n) (body-set n) (nat-type n) (natv-of n)))
		(theorem F skd_blockIs ((P N class) (bound b k set)) #"E. b skv_is P N (pr skl_ends b) -> E. k skv_is P N (pr skl_ends k)"
			`(!! eex b (!! xPut k (! xSetS b) ,(renamed '((k . anr)) (λ (lf rl eq) (rl '(skv_is P N (pr (skl_ends) k)) 'anl))))))
		(theorem F skdDropLow1 ((H O class) (n w z r set) (bound s u set)) #"skd_stack H O w z /\ skd_drop n z r -> pNat n /\ paLT n word_mod64"
			(uses '(s) '(Lsyl anr (Lsyl (bi1i (!! skdStackIs s)) anl)) (note `(Lsyl skd_dropUnder (iand ,(snd (up 1)) ,(snd 'anr)))
				`(iand ,(fst 'anr) ,(uses '(u) `(Lsyl (bi1i (!! skdUnderAt u)) ,(snd 'anr))
					`(Lsyl skdLowN (iand (iand (iand ,(pth 'anr 'anl 'anl) ,(fst (at 2 1))) ,(pth 'anr 'anl 'anr)) (Lsyl anl (Lsyl (bi1i (!! skdStackIs s)) ,(fst (up 3)))))))))))
		(theorem F skd_dropLow ((H O class) (n w z r set)) #"skd_stack H O w z /\ skd_drop n z r -> pNat n /\ paLT n word_mod64" (named 'skdDropLow1))
		(theorem F skdTagLow ((A K class)) #"(pNat A /\ paLT A u10000) /\ (pNat K /\ paLT K u100) -> paLT (pAdd (pMul u100 A) K) word_mod64" (proof (by lia :cert ((1 1) (0 256)))))

		# A rule: for all NAMES, what they have in P gives the run
		(define (rule names body) (named (ialds names `(exp ,body))))
		(theorem F skdTestRule ((I T P R B class) (bound i d l j t k v y x z a b h m o w g1 g2 g3 g4 b1 b2 set)) #"skd_code P B T -> skd_ruleTest I T P R B"
			(rule '(i d l j t k v y x z)
				(let* ((of (λ path (apply pth (cons 'anr path)))) (deep (λ (e p) `(Lsyl ,p ,(up (+ 5 e))))) (nats (λ path (apply of (append '(anl anl anl) path))))
							(tag (of 'anl 'anl 'anr)) (eqs (λ (e k) (renamed (zip (λ (g i) (cons g (at (+ 5 e) i))) '(g1 g2 g3 g4) '(1 2 3 4)) k))) (dr (of 'anl 'anr 'anr 'anr))
							(drop (eqs 0 (λ (lf rl eq) (rl '(skd_drop g2 z x) (deep 0 dr))))))
					`(!! skd_into22 h m o w g1 g2 g3 g4 b1 b2 ,@(routine 25) ,(nats 'anl 'anl) ,(nats 'anl 'anr) ,(nats 'anr 'anl) ,(nats 'anr 'anr) anl
						(mpbird (Lsyl word_ltCongL (mEqTrd ,(at 5 1) ,(deep 0 (fst tag)))) (Lsyl skdTagLow ,(deep 0 (snd tag))))
						(Lsyl anr (Lsyl skd_dropLow (iand anr ,drop)))
						(Lsyl (!! skd_blockIs b b1) ,(of 'anl 'anr 'anl 'anl)) (Lsyl (!! skd_blockIs b b2) ,(of 'anl 'anr 'anl 'anr)) ,(code-at 'anl 25)
						(skd_run25 ,(deep 0 'anl) anr ,(deep 0 (of 'anl 'anr 'anr 'anl))
							(iand (mEqTrd ,(at 5 1) ,(deep 0 (fst tag))) (iand ,(deep 0 (fst (fst (snd tag)))) ,(deep 0 (snd (snd tag))))) ,drop
							,(eqs 1 (λ (lf rl eq) (rl '(skd_goes I T P R B g3 z) `(Lmpd anr ,(deep 1 (of 'anr 'anl))))))
							,(eqs 1 (λ (lf rl eq) (rl '(skd_goes I T P R B g4 x) `(Lmpd anr ,(deep 1 (of 'anr 'anr)))))))))))
		(theorem F pub skd_testRule ((I T P R B class)) #"skd_code P B T -> skd_ruleTest I T P R B" (with-dummies ,(names-of 22) 'skdTestRule))
))
