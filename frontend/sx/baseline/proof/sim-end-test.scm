# `sks_end` at a test: the constructor is there and its fields are left, or the row fails and the next one is tried
(define-library (frontend sx baseline proof sim-end-test)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (frontend sx baseline proof queue-loop) facts clash-nodes)
		(only (frontend sx baseline proof placed) power-ty power-is)
		(only (frontend sx baseline proof sim-rel) closed)
		(only (frontend sx baseline proof sim-state) state-of)
		(only (frontend sx baseline proof sim-left) with-left asks)
		(only (frontend sx baseline proof sim-pats) by-left)
		(only (frontend sx baseline proof sim-go-pats) down)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-end-pats) F) frontend/sx/baseline/proof/sim-end-pats:)
		(prefix (only (logic nat peano ops summand) F) logic/nat/peano/ops/summand:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-end-test"))
		(import-unit F frontend/sx/baseline/proof/sim-end-pats:F)
		(import-unit F logic/nat/peano/ops/summand:F)
		(define V 'xSetS)
		(define any `(La1i ,V))
		(define (head-of p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))

		# -- The word of a constructor with its arity

		(theorem F sksBothTrue ((A B class)) #"sx_isBool A /\ bool_and A B = sx_True -> A = sx_True /\ B = sx_True"
			(split '(Lsyl sx_isBoolInv anl)
				`(iand anr ,(tr2 `(Lsyl ws_ifT ,(head-of 'anr)) '(Lsyl anr anl)))
				(clash-nodes 'False 'True (tr2 `(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,(head-of 'anr)) (La1i ,(sx-sym-ne 'False 'True)))) '(Lsyl anr anl)))))
		(theorem F sksSumTurn((A B class)) #"pNat A /\ pNat B -> pAdd B A = pAdd A B" (proof (by lia)))
		(theorem F sksTagIs ((T K I class))
			#"(sx_isNat T /\ sx_isNat K) /\ sk_tag T K = sx_Some I -> sx_isNat I /\ (natv I = pAdd (pMul u100 (natv T)) (natv K) /\ (paLT (natv T) u10000 /\ paLT (natv K) u100))"
			(let*
				((t (λ (n) (down (pth 'anl 'anl) n))) (k (λ (n) (down (pth 'anl 'anr) n))) (two-to (λ (n) `(La1i ,(power-ty n))))
					(times `(sylc nat_mulTy ,(two-to 8) ,(t 3)))
					(under (λ (x n p) `(mpbid (Lsyl ordLtCongR (La1i ,(power-is n))) (mpbid (sylc sxa_ltV ,x ,(two-to n)) ,p)))))
				(split '(La1i em)
					(note `(Lsyl sksBothTrue (iand (sylc nat_ltTy ,(t 1) ,(two-to 16)) anr))
						(note `(Lsyl sx_Some_inj1 ,(tr2 '(Lsyl ws_ifT (Lsyl anr anl)) (down 'anr 2)))
							`(iand (mpbid (Lsyl congr_sx_isNat anr) (sylc nat_addTy ,(k 3) ,times))
								(iand (mEqTrd (opsSym (Lsyl natvEq anr)) (mEqTrd (sylc sxa_addV ,(k 3) ,times)
										(mEqTrd (Lsyl sksSumTurn (iand (Lsyl natvNat ,times) (Lsyl natvNat ,(k 3))))
											(Lsyl congr_pAdd (iand (mEqTrd (sylc sxa_mulV ,(two-to 8) ,(t 3)) (Lsyl congr_pMul (iand (La1i ,(power-is 8)) ,refl))) ,refl)))))
									(iand ,(under (t 3) 16 '(Lsyl anl (Lsyl anr anl))) ,(under (k 3) 8 '(Lsyl anr (Lsyl anr anl))))))))
					(clash-nodes 'Some 'None (tr2 (down 'anr 1) '(Lsyl ws_ifF anr))))))

		# -- The value under test: the pattern matches only if it has the constructor and as many fields

		(define nat 'sxd_natvSet)
		(define (left n) (string-append "(sx_Cons (sx_fields q (nat_pred (sk_size v)) sx_Z) " n ")"))
		(define tagged "E. a3 (u3 = pr (natv t) a3 /\\ skd_len (natv (sk_count q)) a3)")
		(define con-is "(p = sx_pCon t q /\\ (sx_isNat t /\\ sx_isSPat q))")
		(theorem F sksLeftTop ((Q A N L class) (c n o u g v z l p t q i a f e set) (bound u3 x3 a3 h3 set) (hn #"xSet N") (hl #"xSet L"))
			(string-append "(" con-is " /\\ skq_placed Q A N (sx_dPats " (left "i") " v n a f e) L) /\\ sksLeft Q A c n o u g v z (sx_Cons (sx_at p) l) -> "
				"E. u3 E. x3 (z = pr (skd_val u3) x3 /\\ (E. h3 sxm_binds o u g h3 -> " tagged "))")
			(with-left `(Lmpd (Lsyl (!! sksAsksAt1 q2 l2 r3 c3 u3 x3) ,asks) (Lcom12 (!! eex r3 (!! eex c3 (Lcom12 ,(im-ex '(u3 x3)
				`(iand ,(pth 'anr 'anr 'anl) ,(case-ex '(h3)
					(let* ((got (down 'anr 1)) (known (down (pth 'anl 'anl) 2)) (con (pS (num 2) nat 'srd_patSet))
							(spine `(mEqTrd ,(pth got 'anr 'anr 'anl) (Lsyl congr_sxm_pArg (iand
								(mEqTrd (Lsyl congr_srd_pat ,(fst known)) (sylc srd_patCon ,(pth known 'anr 'anl) ,(pth known 'anr 'anr))) ,refl)))))
						(uses '(k3) `(Lsyl (bi1i (!! sksArgAt k3 ,con ,V ,V ,V)) (mpbid (Lsyl smBindC (iand (iand ,spine ,(pth got 'anr 'anr 'anr)) (iand ,refl ,refl)))
								(mpbid (Lsyl (sksSameAt ,V) ,(down (pth 'anr 'anr 'anr) 2)) anr)))
							(map-ex '(a3) `(Lsyl (bi1i (!! smBindCon a3 ,nat srd_patSet ,V ,V)) (Lsyl anl anr))
								`(iand (Lsyl anl anr) (Lsyl (sksConOk ,V ,V ,V hn hl) (iand (iand ,(down (pth 'anl 'anl 'anr) 4) ,(down (pth 'anl 'anr) 4)) (Lsyl anr anr)))))))))))))))))
		(theorem F sksPatsCon ((Q A class) (k p t q l v n a f e z s b x set))
			(string-append "(k = sx_Cons (sx_at p) l /\\ ((p = sx_pCon t q /\\ ((sx_isNat t /\\ sx_isSPat q) /\\ (sx_isNat n /\\ sx_isSEnv v))) /\\ (z = pr (skd_val (pr (natv t) b)) x /\\ skd_len (natv (sk_count q)) b))) /\\ "
				"sks_sim Q A (sx_dPats k v n a f e) z s -> sks_sim Q A (sx_dPats " (left "l") " v n a f e) z s")
			(by-left 'sksLeftCon 'anl 'anr (closed 'sx_Cons_set (closed 'sx_fields_set V (closed 'nat_predSet (closed 'sk_sizeSet V)) 'sx_Z_set) V) V))

		# -- The row fails

		(theorem F sksLastOr1 ((P X class)) #"(pNat P /\ pNat X) /\ paLT X (ms P) -> X = P \/ paLT X P" (proof (by lia :cert ((0 1)))))
		(theorem F sksPredNat ((A class)) #"xSet A -> pNat (ms A) -> pNat A"
			`(exp (!! opsUse a anl (!! opsUse b (La1i successorExists) (mpbid (Lsyl bNatCong ,(at 2 1)) (Lsyl indNatCv
				(sylc finitePred anr (sylc (!! natSet n) (mpbird (Lsyl bNatCong (Lsyl Tsuceq ,(at 2 1))) ,(snd (up 2))) (Lsyl mSuccBridge anr)))))))))
		(theorem F sksBelowNat ((P X class) (bound d set)) #"xSet X /\ (pNat P /\ paLT X (ms P)) -> pNat X"
			`(sylc sksPredNat anl ,(uses '(d) '(Lsyl Lid (Lsyl anr anr))
				'(Lmpd (mpbird (Lsyl bNatCong (Lsyl anr anr)) (Lsyl pSuccNat (Lsyl anl (Lsyl anr anl)))) (Lmpd (Lsyl indNatCv (Lsyl anl anr))
					(Lsyl pAddNatL (mpbird (Lsyl (noteqd Teqeq1) (Lsyl anr anr)) (Lsyl pPeano1 (Lsyl anl (Lsyl anr anl))))))))))
		(theorem F sksLastOr ((P class) (x set)) #"pNat P /\ paLT x (ms P) -> x = P \/ paLT x P"
			`(Lsyl sksLastOr1 (iand (iand anl (Lsyl (!! sksBelowNat d1) (iand ,any Lid))) anr)))
		(theorem F sksOnlyOne ((G N V W class) (hw #"xSet W")) #"skv_is G N V /\ pr N W e. G -> W = V"
			`(!! opsUse w1 (La1i hw) (mEqTrd (opsSym anr) (Lsyl skv_only (iand (Lsyl anl anl) (sylc xElL (sylc xPairEq ,refl (opsSym anr)) (Lsyl anr anl)))))))
		(define past "(pNat P /\\ A. x A. q A. j (paLT x P -> pr x (pr q j) e. M -> ~ E. h sxm_binds q U G h))")
		(theorem F sksPastE ((M P U G class) (bound x q j h set)) (string-append "sks_past M P U G -> " past) 'Lid)
		(theorem F sksPastI ((M P U G class) (bound x q j h set)) (string-append past " -> sks_past M P U G") 'Lid)
		(theorem F sksNoneC ((Q K U G class) (bound h set)) #"Q = K -> (~ E. h sxm_binds Q U G h <-> ~ E. h sxm_binds K U G h)" (proof (by congr)))
		(theorem F sksPastNext ((m p u g q j set) (bound h set))
			#"(sks_past m p u g /\ skv_is m p (pr q j)) /\ ~ E. h sxm_binds q u g h -> sks_past m (ms p) u g"
			`(Lsyl (!! sksPastI x1 q1 j1 h) (iand (Lsyl pSuccNat (Lsyl sksPastNat (Lsyl anl anl))) (!! iald x1 (!! iald q1 (!! iald j1 (exp (exp
				,(split `(Lsyl sksLastOr (iand (Lsyl sksPastNat ,(down '(Lsyl anl anl) 2)) (Lsyl anr anl)))
					`(mpbird (Lsyl (!! sksNoneC h) ,(fst `(xInjD ,V ,V ,V ,V (Lsyl (sksOnlyOne (xSetP ,V ,V)) (iand ,(down '(Lsyl anr anl) 3)
						(sylc xElL (sylc xPairEq anr ,refl) (Lsyl anr anl))))))) ,(down 'anr 3))
					`(Lmpd (Lsyl anr anl) (Lmpd anr ,(all-of '(x1 q1 j1) `(Lsyl anr (Lsyl (!! sksPastE x1 q1 j1 h) ,(down '(Lsyl anl anl) 3)))))))))))))))

		(define failing "(natv F = Tb1 (Tb1 (Tb1 u1)) \\/ E. d E. y (skq_placed Q A (natv F) d y /\\ sks_row Q A d X M (ms P) B U G C))")
		(theorem F sksFailE ((Q A F X M P B U G C class) (bound d y set)) (string-append "sksOnFail Q A F X M P B U G C -> " failing) 'Lid)
		(theorem F sksGoesAtC ((I T P R B N M Z class)) "N = M -> (skd_goes I T P R B N Z <-> skd_goes I T P R B M Z)" (proof (by congr)))
		(theorem F sksGoesThere ((I T P R B N Z class) (bound b set)) "skd_goes I T P R B N Z -> E. b skv_is P N (pr skl_ends b)"
			(with-dummies (h m o w) '(!! eximi b anl)))
		(theorem F sksGoes15 ((I T P R B F class) (z set)) "skd_rules I T P R B /\\ natv F = Tb1 (Tb1 (Tb1 u1)) -> skd_goes I T P R B (natv F) z"
			`(mpbird (Lsyl sksGoesAtC anr) (Lsyl (Lsyl anr (sksNoneRule ,V)) anl)))
		(theorem F sksFailThere ((I T R B Q A F X M P S U G C class) (bound b set))
			"skd_rules I T (yod_prog Q) R B /\\ sksOnFail Q A F X M P S U G C -> E. b skv_is (yod_prog Q) (natv F) (pr skl_ends b)"
			(with-dummies (z1) (split-ex '(Lsyl (!! sksFailE d1 y1) anr) `(Lsyl (!! sksGoesThere b) (Lsyl sksGoes15 (iand (Lsyl anl anl) anr)))
				'(d1 y1) '(Lsyl (!! skq_there b) (Lsyl anl anr)))))
		(define given "(skd_rules I T (yod_prog Q) R B /\\ sksOn X Q A I T R B s)")
		(theorem F sksFailGoes ((X Q A I T R B class) (f o m p b u g c s set))
			(string-append "(" given " /\\ (s = sxm_rt u (pr (sxm_kMatch m b g) c) /\\ sks_past m (ms p) u g)) /\\ sksOnFail Q A f o m p b u g c -> skd_goes I T (yod_prog Q) R B (natv f) o")
			(split-ex '(Lsyl (!! sksFailE d1 y1) anr) `(Lsyl sksGoes15 (iand ,(down (pth 'anl 'anl 'anl) 1) anr))
				'(d1 y1) `(Lsyl (sksOnGoes ,nat ,V ,V ,V) (iand ,(down (pth 'anl 'anl 'anr) 1) (iand (Lsyl anl anr) (Lsyl sksGoesHere
					(mpbird (Lsyl congr_sks_sim (iand ,refl (iand ,refl (iand ,refl (iand ,refl ,(down (pth 'anl 'anr 'anl) 1))))))
						(Lsyl sksOfRows (Lsyl ,(state-of 'sks_rows V 'smMsSet V V V V) (iand ,(down (pth 'anl 'anr 'anr) 1) (Lsyl anr anr)))))))))))

		# -- The test

		(define at-test
			(string-append "(((" given " /\\ ((sx_isNat t /\\ sx_isSPat q) /\\ ((sx_isNat n /\\ sx_isSEnv v) /\\ (sx_isNat a /\\ sx_isNat f)))) /\\ sks_sim Q A (sx_dPats k v n a f e) z s) /\\ "
				"((k = sx_Cons (sx_at p) l /\\ (p = sx_pCon t q /\\ sk_tag t (sk_count q) = sx_Some w)) /\\ skq_placed Q A N (sx_dPats k v n a f e) l0))"))
		# what `at-test` has, in a context with N facts more
		(define (on n) (down (pth 'anl 'anl 'anl) n))
		(define (types n) (down (pth 'anl 'anl 'anr) n))
		(define (con-ty n) (pth (types n) 'anl))
		(define (sim n) (down (pth 'anl 'anr) n))
		(define (is n) (down (pth 'anr 'anl) n))
		(define (placed n) (down '(Lsyl anr anr) n))
		(define (step n) `(iand ,(placed n) (Lsyl sksStepTest ,(facts (fst (is n)) (fst (snd (is n))) (snd (snd (is n)))))))
		(theorem F sksTestGoes ((X Q A I T R B N class) (k v n a f e l z s l0 p t q w u x set) (bound b set))
			(string-append "(" at-test " /\\ z = pr (skd_val u) x) /\\ E. b (u = pr (natv t) b /\\ skd_len (natv (sk_count q)) b) -> skd_goes I T (yod_prog Q) R B (natv l0) z")
			`(imp ,(case-ex '(b)
				`(Lsyl (sksOnLater ,(closed 'sx_dPats_set (closed 'sx_Cons_set (closed 'sx_fields_set V (closed 'nat_predSet (closed 'sk_sizeSet V)) 'sx_Z_set) V) V V V V V) ,V)
					(iand ,(snd (on 2)) (iand ,(step 2) (Lsyl sksGoesHere (Lsyl sksPatsCon (iand
						(iand ,(fst (is 2)) (iand (iand ,(fst (snd (is 2))) (iand ,(con-ty 2) ,(pth (types 2) 'anr 'anl)))
							(iand (mEqTrd (Lsyl anr anl) (sylc xPairEq (Lsyl congr_skd_val (Lsyl anl anr)) ,refl)) (Lsyl anr anr))))
						,(sim 2))))))))))
		(theorem F sksEndTest ((X Q A I T R B N class) (k v n a f e l z s l0 p t q w set))
			(string-append at-test " -> "
				"skd_does I T (yod_prog Q) R B (sk_to (sx_B1 (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z))))) (sx_Cons w (sx_Cons a sx_Nil)) (sx_Cons l0 (sx_Cons f sx_Nil))) z")
			(note `(Lsyl sksTagIs (iand (iand ,(fst (con-ty 0)) (Lsyl sk_countTy ,(snd (con-ty 0)))) ,(snd (snd (is 0)))))
				(uses '(k4) `(Lsyl (!! sksLater k4) ,(step 1))
					(uses '(m1 p1 b1 u1 g1 c1 q1 j1 o1) `(Lsyl (!! sksPatsOut m1 p1 b1 u1 g1 c1 q1 j1 o1) ,(sim 2))
						(uses '(u3 x3) `(Lsyl (!! sksLeftTop u3 x3 a3 h3 ,nat ,V) (iand (iand (iand ,(fst (snd (is 3))) ,(con-ty 3)) (Lsyl anr anl))
								(mpbid (Lsyl congr_sksLeft ,(foldr (λ (p q) (if q `(iand ,p ,q) p)) #false (append (map (λ (i) refl) (iota 0 1 9)) (list (fst (is 3))))))
									,(pth 'anr 'anr 'anr 'anl))))
							(let* ((word (down 'anr 3)) (state (down 'anr 1)) (row (pth state 'anr 'anl)) (fail (pth state 'anr 'anr 'anr 'anr))
									(z-is (λ (n) (down '(Lsyl anl anr) n))))
								`(Lmpd (iand
										(iand (iand (iand (iand ,(fst word) ,(pth (types 4) 'anr 'anr 'anl)) (iand (Lsyl (Lsyl anl anr) (Lsyl anl (Lsyl skq_type ,(placed 4)))) ,(pth (types 4) 'anr 'anr 'anr)))
												(iand ,(fst (snd word)) (iand (iand (Lsyl natvNat ,(fst (con-ty 4))) ,(pth word 'anr 'anr 'anl)) (iand (Lsyl natvNat (Lsyl sk_countTy ,(snd (con-ty 4)))) ,(pth word 'anr 'anr 'anr)))))
											(iand (iand (Lsyl (!! skq_there b3) ,(down 'anr 2)) (Lsyl (!! sksFailThere b3) (iand ,(fst (on 4)) ,fail)))
												(iand ,(z-is 0) ,(pth state 'anr 'anr 'anr 'anl))))
										(iand
											(exp (Lsyl (!! sksTestGoes a3) (iand (iand ,(up 5) ,(z-is 1)) anr)))
											(exp (Lsyl sksFailGoes (iand (iand ,(on 5) (iand ,(down (fst state) 1)
													(Lsyl (!! sksPastNext h3) (iand ,(down (fst row) 1) (mtd anr ,(down '(Lsyl anr anr) 1))))))
												,(down fail 1))))))
									(Lsyl (!! sksTestRule a3 b3 ,V ,V ,V ,V ,nat ,nat ,V ,V ,V ,V) ,(fst (on 4))))))))))))
