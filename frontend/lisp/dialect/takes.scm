# What a call of a closure takes, in terms of the rests of the list of arguments
(define-library (frontend lisp dialect takes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset tcong)
		(only (frontend sx text terms) eqs)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(frontend lisp dialect every)
		(prefix (only (frontend lisp dialect drop) F) frontend/lisp/dialect/drop:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/dialect/takes"))
		(import-unit F frontend/lisp/dialect/drop:F)
		(define V 'xSetS)
		(define nil (tset '(0 . 0)))
		(define pair (tset '(2 v . t)))
		(define nat-0 '(La1i pZeroNat))
		# a proof of `ll_drop A N T` from that of the equal one
		(define (drop-is a n t p) `(mpbird (Lsyl ldrDropC (iand ,a (iand ,n ,t))) ,p))

		(theorem F ltkClose ((G wff) (R X Y class) (bound x y i set) (h #"((G /\ x = X) /\ y = Y) /\ x es. i -> iterEdge i y R"))
			#"(G /\ sx_ind R X) /\ xSet Y -> sx_ind R Y"
			'(Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl (!! sx_indI1c x y (exp (exp (!! iald i (exp h))))) (Lsyl anl anl)))))
		(theorem F ltkLeaf ((G wff) (R Y class) (bound y i set) (h #"G /\ y = Y -> iterEdge i y R")) #"G /\ xSet Y -> sx_ind R Y"
			'(imp (!! sx_indI0c y (exp (!! iald i h)))))
		(define (leaf at step set) (named `(Lsyl (!! ltkLeaf q1 q2 (Lsyl (bi2i ,at) ,step)) (iand Lid (La1i ,(tset set))))))
		(define (close at step set) (named `(Lsyl (!! ltkClose q1 q2 q3 (Lsyl (bi2i ,at) ,step)) (iand Lid (La1i ,(tset set))))))
		(define step '(:steps (by decide)))

		# -- The rests of a list

		(theorem F ltkFirstStep ((a y i set)) #"mz = mz /\ y = pr a (pr mz a) -> ldrStep i y" step)
		(theorem F ltkFirstOf ((a set)) #"mz = mz -> ll_drop a mz a" (leaf 'ldrStepAt 'ltkFirstStep '(a 0 . a)))
		(theorem F pub ll_dropFirst ((a set)) #"ll_drop a mz a" '(ax_mp mEqId ltkFirstOf))
		(theorem F ltkMoreStep ((b a v n m t x y i set)) #"(((b = lm_pair v a /\ m = pAdd n u1) /\ x = pr a (pr n t)) /\ y = pr b (pr m t)) /\ x es. i -> ldrStep i y"
			step)
		(theorem F ltkMore ((b a v n m t set)) #"(b = lm_pair v a /\ m = pAdd n u1) /\ ll_drop a n t -> ll_drop b m t" (close 'ldrStepAt 'ltkMoreStep '(b m . t)))
		(theorem F ltkSuc ((N class)) #"pNat N -> ms N = pAdd N u1" (proof (by lia)))
		(theorem F pub ll_dropNext ((v a n t set)) #"pNat n /\ ll_drop a n t -> ll_drop (lm_pair v a) (ms n) t"
			(named (wits `((q1 ,(tset '(2 v . a))) (q2 smMsSet))
				`(mpbid (Lsyl ldrDropC (iand ,(at 2 1) (iand ,(at 2 2) ,refl)))
					(Lsyl ltkMore (iand (iand ,(at 2 1) (mEqTrd ,(at 2 2) (Lsyl ltkSuc ,(fst (up 2))))) ,(snd (up 2))))))))
		(theorem F ltkRestOf ((a n t set)) #"pNat n /\ ll_drop a (ms n) t -> ldrRest a n t" 'ldrRestOf)
		(theorem F ltkLast ((a n t set)) #"ll_drop a n t -> ldrLast a n t" `(ldrLastOf ,V))
		(theorem F ltkZero ((a t set)) #"ll_drop a mz t -> t = a" 'll_dropZero)
		(theorem F ltkNat ((a n t set)) #"ll_drop a n t -> pNat n" 'll_dropNat)
		(define F (fold (over-classes '()) F
			(list
				(list 'll_dropFirst '(a) "ll_drop a mz a") (list 'll_dropNext '(v a n t) "pNat n /\\ ll_drop a n t -> ll_drop (lm_pair v a) (ms n) t")
				(list 'ltkRestOf '(a n t) "pNat n /\\ ll_drop a (ms n) t -> ldrRest a n t") (list 'ltkLast '(a n t) "ll_drop a n t -> ldrLast a n t")
				(list 'ltkZero '(a t) "ll_drop a mz t -> t = a") (list 'ltkNat '(a n t) "ll_drop a n t -> pNat n"))))
		(define first '(La1i ll_dropFirst))

		# BODY with `a = lm_pair w b /\ ll_drop b k T` behind the context, from P : ll_drop a (ms k) T
		(define (rest n t nat p body) (uses '(w b) `(Lsyl (!! ldrRestE w b) (Lsyl (ltkRestOfAt ,V ,n ,t) (iand ,nat ,p))) body))
		# a step has the context `(pNat k /\ all k) /\ D`
		(define nat-k (fst (fst 'Lid)))
		(define hyp (snd (fst 'Lid)))
		(define (down p) `(Lsyl ,p anl))

		(define after (λ (k a) (str "ll_drop " a " " k " (lm_pair v t) -> ll_drop " a " (ms " k ") t")))
		(define F (every F 'ltkAfter '(v t) '(a) after))
		(theorem F ltkAfter0 ((v t a set)) (after "mz" "a") (drop-is `(opsSym (ltkZeroAt ,V ,pair)) refl refl `(Lsyl (ll_dropNextAt ,V ,V ,(num 0) ,V) (iand ,nat-0 ,first))))
		(theorem F ltkAfterS ((v t a k set) (bound w b a1 set)) (str "pNat k /\\ ltkAfterAll v t k -> (" (after "(ms k)" "a") ")")
			`(exp ,(rest V pair nat-k 'anr
				(drop-is (fst 'anr) refl refl `(Lsyl (ll_dropNextAt ,V ,V smMsSet ,V) (iand (Lsyl pSuccNat ,(down nat-k)) (Lmpd ,(snd 'anr) (Lsyl (!! ltkAfterAt a1 ,V) ,(down hyp)))))))))
		(define F (induct F 'ltkAfter '((v t set)) '(v t) '(a) '(w b a1) #false 'ltkAfter0 '(!! ltkAfterS w b a1)))
		(theorem F pub ll_dropAfter ((a j v t set)) #"ll_drop a j (lm_pair v t) -> ll_drop a (ms j) t"
			(named `(Lmpd Lid (Lsyl (!! ltkAfterAt q1 ,V) (Lsyl (!! ltkAfterOf q1 q2 q3 q4 q5 q6) (ltkNatAt ,V ,V ,pair))))))

		(def F local ltkHas ((A J T class) (dummy v set)) wff #"E. v ll_drop A J (lm_pair v T)")
		(theorem F ltkHasI ((A J T class) (bound v set)) #"(E. v ll_drop A J (lm_pair v T)) -> ltkHas A J T" 'Lid)
		(theorem F ltkHasE ((A J T class) (bound v set)) #"ltkHas A J T -> E. v ll_drop A J (lm_pair v T)" 'Lid)
		(theorem F ltkPairC ((A B C D class)) #"A = B /\ C = D -> lm_pair A C = lm_pair B D" (proof (by congr)))
		(define before (λ (k a) (str "ll_drop " a " (ms " k ") t -> ltkHas " a " " k " t")))
		(define F (every F 'ltkBefore '(t) '(a) before))
		(theorem F ltkBefore0 ((t a set) (bound w b set)) (before "mz" "a")
			(rest (num 0) V nat-0 'Lid
				(note `(Lsyl (ltkZeroAt ,V ,V) ,(snd 'anr))
					`(Lsyl (!! ltkHasI w) (Lsyl (!! iex w)
						,(drop-is `(mEqTrd ,(fst '(Lsyl anr anl)) (opsSym (Lsyl ltkPairC (iand ,refl anr)))) refl refl `(La1i (ll_dropFirstAt ,(tset '(2 w . t))))))))))
		(theorem F ltkBeforeS ((t a k set) (bound w b v a1 set)) (str "pNat k /\\ ltkBeforeAll t k -> (" (before "(ms k)" "a") ")")
			`(exp ,(rest 'smMsSet V `(Lsyl pSuccNat ,nat-k) 'anr
				(uses '(v) `(Lsyl (!! ltkHasE v) (Lmpd ,(snd 'anr) (Lsyl (!! ltkBeforeAt a1 ,V) ,(down hyp))))
					`(Lsyl (!! ltkHasI v) (Lsyl (!! iex v)
						,(drop-is (fst '(Lsyl anr anl)) refl refl `(Lsyl (ll_dropNextAt ,V ,V ,V ,(tset '(2 v . t))) (iand ,(down (down nat-k)) anr)))))))))
		(define F (induct F 'ltkBefore '((t set)) '(t) '(a) '(w b v a1) #false '(!! ltkBefore0 w b) '(!! ltkBeforeS w b v a1)))
		(theorem F pub ll_dropBefore ((a j t set) (bound v set)) #"pNat j /\ ll_drop a (ms j) t -> E. v ll_drop a j (lm_pair v t)"
			(named `(Lsyl (!! ltkHasE v) (Lmpd anr (Lsyl (!! ltkBeforeAt q1 ,V) (Lsyl (!! ltkBeforeOf q1 q2 q3 q4 q5 q6 q7) anl))))))

		# -- The length

		(theorem F ltkNoPair ((w b set)) #"lm_nil = lm_pair w b -> mz = u1" (proof (by decide)))
		(theorem F ltkSame ((a v b w c set)) #"a = lm_pair v b /\ a = lm_pair w c -> v = w /\ b = c" (proof (by decide)))
		(def F local ltkGap ((T K N class) (dummy d set)) wff #"E. d (pAdd K d = N /\ ll_drop T d lm_nil)")
		(theorem F ltkGapI ((T K N class) (bound d set)) #"(E. d (pAdd K d = N /\ ll_drop T d lm_nil)) -> ltkGap T K N" 'Lid)
		(theorem F ltkGapE ((T K N class) (bound d set)) #"ltkGap T K N -> E. d (pAdd K d = N /\ ll_drop T d lm_nil)" 'Lid)
		(define under (λ (k a n) (str "ll_drop " a " " n " lm_nil /\\ ll_drop " a " " k " t -> ltkGap t " k " " n)))
		(define F (every F 'ltkUnder '(t) '(a n) under))
		(theorem F ltkNone ((N D class)) #"pNat N /\ D = N -> pAdd mz D = N" (proof (by lia :cert ((0 1)))))
		(theorem F ltkUnder0 ((t a n set) (bound d set)) (under "mz" "a" "n")
			`(Lsyl (!! ltkGapI d) (!! xPut d ,V (iand (Lsyl ltkNone (iand (Lsyl (ltkNatAt ,V ,V ,nil) ,(fst 'anl)) anr))
				,(drop-is `(Lsyl (ltkZeroAt ,V ,V) ,(snd 'anl)) 'anr refl (fst 'anl))))))
		(theorem F ltkOneMore ((K D J N class)) #"((pNat K /\ pNat D) /\ pAdd K D = J) /\ N = pAdd J u1 -> pAdd (ms K) D = N" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F ltkUnderS ((t a n k set) (bound w b v c j d a1 n1 set)) (str "pNat k /\\ ltkUnderAll t k -> (" (under "(ms k)" "a" "n") ")")
			`(exp ,(rest V V nat-k (snd 'anr)
				(split-ex `(Lsyl (ltkLastAt ,V ,V ,nil) ,(fst '(Lsyl anr anl)))
					`(sylc absurd (La1i ,(ne 0 1)) (Lsyl ltkNoPair ,(tr2 `(opsSym ,(snd 'anr)) (fst '(Lsyl anr anl)))))
					'(v c j)
					(note `(Lsyl ltkSame (iand ,(fst (snd 'anr)) ,(fst '(Lsyl anr anl))))
						(uses '(d) `(Lsyl (!! ltkGapE d) (Lmpd (iand ,(drop-is `(opsSym ,(snd 'anr)) refl refl (pth (up 1) 'anr 'anl 'anl)) ,(snd (at 3 1)))
								(Lsyl (!! ltkUnderAt a1 n1 ,V ,V) ,(snd (fst (up 3))))))
							`(Lsyl (!! ltkGapI d) (Lsyl (!! iex d) (iand
								(Lsyl ltkOneMore (iand (iand (iand ,(fst (fst (up 4))) (Lsyl (ltkNatAt ,V ,V ,nil) ,(snd 'anr))) ,(fst 'anr)) ,(snd (snd (at 3 1)))))
								,(snd 'anr))))))))))
		(define F (induct F 'ltkUnder '((t set)) '(t) '(a n) '(w b v c j0 d a1 n1) #false '(!! ltkUnder0 d) '(!! ltkUnderS w b v c j0 d a1 n1)))
		(theorem F pub ll_dropUnder ((a n m t set) (bound d set)) #"ll_drop a n lm_nil /\ ll_drop a m t -> E. d (pAdd m d = n /\ ll_drop t d lm_nil)"
			(named `(Lsyl (!! ltkGapE d) (Lmpd Lid (Lsyl (!! ltkUnderAt q1 q2 ,V ,V) (Lsyl (!! ltkUnderOf q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12) (Lsyl (ltkNatAt ,V ,V ,V) anr)))))))

		(def F local ltkSome ((A M class) (dummy t set)) wff #"E. t ll_drop A M t")
		(theorem F ltkSomeI ((A M class) (bound t set)) #"(E. t ll_drop A M t) -> ltkSome A M" 'Lid)
		(theorem F ltkSomeE ((A M class) (bound t set)) #"ltkSome A M -> E. t ll_drop A M t" 'Lid)
		(define any (λ (k m) (str "pNat " m " /\\ pAdd " m " " k " = n -> ltkSome a " m)))
		(define F (every F 'ltkAny '(a n) '(m) any))
		(theorem F ltkAll ((M N class)) #"pNat M /\ pAdd M mz = N -> M = N" (proof (by lia :cert ((0 1)))))
		(theorem F ltkAny0 ((a n m set) (bound t set)) (str "ll_drop a n lm_nil -> (" (any "mz" "m") ")")
			`(exp (Lsyl (!! ltkSomeI t) (!! xPut t ,nil ,(drop-is refl '(Lsyl ltkAll (Lsyl anr anl)) 'anr (fst 'anl))))))
		(theorem F ltkMove ((M K N class)) #"(pNat M /\ pNat K) /\ pAdd M (ms K) = N -> pNat (ms M) /\ pAdd (ms M) K = N" (proof (by lia :cert (#false ((0 1))))))
		(theorem F ltkAnyS ((a n m k set) (bound t v m1 u set)) (str "(ll_drop a n lm_nil /\\ pNat k) /\\ ltkAnyAll a n k -> (" (any "(ms k)" "m") ")")
			`(exp ,(uses '(t) `(Lsyl (!! ltkSomeE t) (Lmpd (Lsyl ltkMove (iand (iand ,(fst 'anr) ,(snd nat-k)) ,(snd 'anr))) (Lsyl (!! ltkAnyAt m1 smMsSet) ,hyp)))
				(uses '(v) `(Lsyl (!! ll_dropBefore v) (iand ,(fst '(Lsyl anr anl)) anr))
					`(Lsyl (!! ltkSomeI u) (!! xPut u ,(tset '(2 v . t)) ,(drop-is refl refl 'anr '(Lsyl anr anl))))))))
		(define F (induct F 'ltkAny '((a n set)) '(a n) '(m) '(t v m1 u) "ll_drop a n lm_nil" '(!! ltkAny0 t) '(!! ltkAnyS t v m1 u)))
		(theorem F pub ll_dropAny ((a n m d set) (bound t set)) #"ll_drop a n lm_nil /\ ((pNat m /\ pNat d) /\ pAdd m d = n) -> E. t ll_drop a m t"
			(named `(Lsyl (!! ltkSomeE t) (Lmpd (iand ,(pth 'anr 'anl 'anl) ,(snd 'anr)) (Lsyl (!! ltkAnyAt q1 ,V)
				(Lmpd ,(pth 'anr 'anl 'anr) (Lsyl (!! ltkAnyOf q1 q2 q3 q4 q5 q6 q7) anl)))))))

		# -- What a call takes

		(def F ll_restItem ((A M R I V class) (dummy s set)) wff #"(paLT I M /\ E. s ll_drop A I (lm_pair V s)) \/ (I = M /\ V = R)")
		(def F ll_restFrame ((A M R C class) (dummy i v t set)) wff #"ll_drop C (ms M) lm_nil /\ A. i A. v A. t (ll_drop C i (lm_pair v t) -> ll_restItem A M R i v)")
		(theorem F ltkItemC ((A M R C I V T class) (i v t set))
			#"i = I /\ (v = V /\ t = T) -> ((ll_drop C i (lm_pair v t) -> ll_restItem A M R i v) <-> (ll_drop C I (lm_pair V T) -> ll_restItem A M R I V))" (proof (by congr)))
		(theorem F pub ll_restAt ((A M R C class) (i v t set)) #"ll_restFrame A M R C -> ll_drop C i (lm_pair v t) -> ll_restItem A M R i v"
			(named (wits `((q1 ,V) (q2 ,V) (q3 ,V)) `(mpbid (Lsyl ltkItemC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(all-of '(q1 q2 q3) (snd (up 3)))))))
		(def F local ltkTakeStep ((i y set) (dummy v a r n c set)) wff
			(flat #"y = pr lm_nil (pr (ll_count mz mz) lm_nil) \/ E. a y = pr a (pr (ll_count u1 mz) (lm_one a)) \/
				E. v E. a E. r E. n E. c (pr a (pr (ll_count r n) c) e. i /\ y = pr (lm_pair v a) (pr (ll_count r (pAdd n u1)) (lm_pair v c)))"))
		(theorem F ltkTakeStepC ((i y j x set)) #"i = j /\ y = x -> (ltkTakeStep i y <-> ltkTakeStep j x)" (proof (by congr)))
		(theorem F ltkTakeAt ((i y set)) #"iterEdge i y ll_takesRule <-> ltkTakeStep i y"
			(with-dummies (d1 d2 d3 d4 d5) `(!! relationAt i1 y1 @ exp @ Lsyl ltkTakeStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F ltkTakesC ((A B N M C D class)) #"A = B /\ (N = M /\ C = D) -> (ll_takes A N C <-> ll_takes B M D)" (proof (by congr)))
		(theorem F ltkCountC ((R N M class)) #"N = M -> ll_count R N = ll_count R M" (proof (by congr)))
		(define (takes-as rule a n c p) `(,rule (Lsyl ltkTakesC (iand ,a (iand ,n ,c))) ,p))
		(theorem F ltkNoneStep ((a n y i set)) #"(a = lm_nil /\ n = ll_count mz mz) /\ y = pr a (pr n a) -> ltkTakeStep i y" step)
		(theorem F ltkTakesNone ((a n set)) #"a = lm_nil /\ n = ll_count mz mz -> ll_takes a n a" (leaf 'ltkTakeAt 'ltkNoneStep '(a n . a)))
		(theorem F ltkAllStep ((a n c y i set)) #"(n = ll_count u1 mz /\ c = lm_one a) /\ y = pr a (pr n c) -> ltkTakeStep i y" step)
		(theorem F ltkTakesAll ((a n c set)) #"n = ll_count u1 mz /\ c = lm_one a -> ll_takes a n c" (leaf 'ltkTakeAt 'ltkAllStep '(a n . c)))
		(theorem F ltkOverStep ((b m d v a n r j c x y i set))
			(flat #"(((b = lm_pair v a /\ ((n = ll_count r j /\ m = ll_count r (pAdd j u1)) /\ d = lm_pair v c)) /\ x = pr a (pr n c)) /\
				y = pr b (pr m d)) /\ x es. i -> ltkTakeStep i y") step)
		(theorem F ltkOver ((b m d v a n r j c set))
			#"(b = lm_pair v a /\ ((n = ll_count r j /\ m = ll_count r (pAdd j u1)) /\ d = lm_pair v c)) /\ ll_takes a n c -> ll_takes b m d"
			(close 'ltkTakeAt 'ltkOverStep '(b m . d)))
		(define next "pNat j /\\ ll_takes a (ll_count r j) c -> ll_takes (lm_pair v a) (ll_count r (ms j)) (lm_pair v c)")
		(theorem F ltkTakesNext ((v a r j c set)) next
			(named (wits `((q1 ,(tset '(2 v . a))) (q2 (xSetP ,V smMsSet)) (q3 ,(tset '(2 v . c))) (q4 ,(tset '(r . j))))
				(let ((is (λ (i) (at 4 i))))
					(takes-as 'mpbid (is 1) (is 2) (is 3)
						`(Lsyl ltkOver (iand (iand ,(is 1) (iand (iand ,(is 4) (mEqTrd ,(is 2) (Lsyl ltkCountC (Lsyl ltkSuc ,(fst (up 4)))))) ,(is 3)))
							,(takes-as 'mpbird refl (is 4) refl (snd (up 4))))))))))
		(define F (fold (over-classes '()) F (list (list 'ltkTakesNext '(v a r j c) next))))

		(define fixed (λ (k a) (str "ll_drop " a " " k " lm_nil -> ll_takes " a " (ll_count mz " k ") " a)))
		(define F (every F 'ltkFixed '() '(a) fixed))
		(theorem F ltkFixed0 ((a set) (bound n set)) (fixed "mz" "a")
			`(!! opsUse n (La1i ,(tset '(0 . 0))) ,(takes-as 'mpbid refl 'anr refl `(Lsyl ltkTakesNone (iand (opsSym (Lsyl (ltkZeroAt ,V ,nil) anl)) anr)))))
		(theorem F ltkFixedS ((a k set) (bound w b a1 set)) (str "pNat k /\\ ltkFixedAll k -> (" (fixed "(ms k)" "a") ")")
			`(exp ,(rest V nil nat-k 'anr
				(takes-as 'mpbird (fst 'anr) refl (fst 'anr)
					`(Lsyl (ltkTakesNextAt ,V ,V ,(num 0) ,V ,V) (iand ,(down nat-k) (Lmpd ,(snd 'anr) (Lsyl (!! ltkFixedAt a1 ,V) ,(down hyp)))))))))
		(define F (induct F 'ltkFixed '() '() '(a) '(n w b a1) #false '(!! ltkFixed0 n) '(!! ltkFixedS w b a1)))
		(theorem F pub ll_takesFixed ((a n set)) #"ll_drop a n lm_nil -> ll_takes a (ll_count mz n) a"
			(named `(Lmpd Lid (Lsyl (!! ltkFixedAt q1 ,V) (Lsyl (!! ltkFixedOf q1 q2 q3 q4 q5 q6 q7) (ltkNatAt ,V ,V ,nil))))))

		(theorem F ltkIn ((A wff) (bound t set) (B (wff t))) #"A /\ E. t B -> E. t (A /\ B)" '(imp (!! eximd t (exp Lid))))
		(theorem F pub ll_restLength ((A M R C class)) #"ll_restFrame A M R C -> ll_drop C (ms M) lm_nil" (named '(!! anl)))
		(theorem F ltkItemI ((A M R I V class) (bound s set)) #"paLT I M /\ E. s ll_drop A I (lm_pair V s) -> ll_restItem A M R I V" 'orl)
		(theorem F ltkItemR ((A M R I V class) (bound s set)) #"I = M /\ V = R -> ll_restItem A M R I V" (named '(!! orr)))
		(theorem F ltkItemE ((A M R I V class) (bound s set)) #"ll_restItem A M R I V -> I = M /\ V = R \/ E. s (paLT I M /\ ll_drop A I (lm_pair V s))"
			'(eori (Lsyl orr (!! ltkIn s)) orl))
		(theorem F ltkSameNil ((c v t r set)) #"c = lm_pair v t /\ c = lm_one r -> v = r /\ t = lm_nil" (proof (by decide)))
		(theorem F ltkNilEnd ((j v t set) (bound w b k set)) #"ll_drop lm_nil j (lm_pair v t) -> mz = u1"
			(split-ex `(ltkLastAt ,nil ,V ,pair) `(Lsyl ltkNoPair (opsSym ,(snd 'anr))) '(w b k) `(Lsyl ltkNoPair ,(fst (snd 'anr)))))
		(theorem F ltkItem0 ((a r c i v t set) (bound w b j s u set)) #"(r = a /\ c = lm_one r) /\ ll_drop c i (lm_pair v t) -> ll_restItem a mz r i v"
			(split-ex `(Lsyl (ltkLastAt ,V ,V ,pair) anr)
				`(Lsyl (!! ltkItemR s) (iand ,(fst 'anr) ,(fst `(Lsyl ltkSameNil (iand (opsSym ,(snd 'anr)) ,(snd (fst 'anl)))))))
				'(w b j)
				`(sylc absurd (La1i ,(ne 0 1)) (Lsyl (!! ltkNilEnd w b u)
					,(drop-is `(opsSym ,(snd `(Lsyl ltkSameNil (iand ,(fst (snd 'anr)) ,(snd (fst 'anl)))))) refl refl (fst (fst 'anr)))))))
		(theorem F ltkBelow0 ((I K class)) #"pNat K /\ I = mz -> paLT I (ms K)" (proof (by lia :cert ((0 1)))))
		(theorem F ltkBelowS ((I J K class)) #"(pNat J /\ paLT J K) /\ I = pAdd J u1 -> paLT I (ms K)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F ltkIsS ((I J K class)) #"(pNat J /\ J = K) /\ I = pAdd J u1 -> I = ms K" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F ltkItemS ((a w b k r c d i v t set) (bound u e j s set))
			#"(((pNat k /\ a = lm_pair w b) /\ ll_restFrame b k r c) /\ d = lm_pair w c) /\ ll_drop d i (lm_pair v t) -> ll_restItem a (ms k) r i v"
			(let* ((base (λ (d) (fst (fst (up d))))) (natural (λ (d) (fst (fst (base d))))) (is-a (λ (d) (snd (fst (base d))))) (is-d (λ (d) (snd (fst (up d))))))
				(split-ex `(Lsyl (ltkLastAt ,V ,V ,pair) anr)
					`(Lsyl (!! ltkItemI s) (iand (Lsyl ltkBelow0 (iand ,(natural 1) ,(fst 'anr)))
						(!! xPut s ,V ,(drop-is `(mEqTrd ,(is-a 2) (Lsyl ltkPairC (iand (opsSym ,(fst `(Lsyl ltkSame (iand (opsSym ,(snd '(Lsyl anr anl))) ,(is-d 2))))) (opsSym anr))))
							(fst '(Lsyl anr anl)) refl `(La1i (ll_dropFirstAt ,(tset '(2 v . s))))))))
					'(u e j)
					(let ((nat-j (λ (d) (snd (fst (at d 1))))) (is-i (λ (d) (snd (snd (at d 1))))))
						(note (drop-is `(opsSym ,(snd `(Lsyl ltkSame (iand ,(fst (snd 'anr)) ,(is-d 1))))) refl refl (fst (fst 'anr)))
							(split-ex `(Lsyl (!! ltkItemE s) (Lmpd anr (Lsyl ll_restAt ,(snd (base 2)))))
								`(Lsyl (!! ltkItemR s) (iand (Lsyl ltkIsS (iand (iand ,(nat-j 3) ,(fst 'anr)) ,(is-i 3))) ,(snd 'anr)))
								'(s)
								`(Lsyl (!! ltkItemI s) (iand (Lsyl ltkBelowS (iand (iand ,(nat-j 3) ,(fst 'anr)) ,(is-i 3)))
									(Lsyl (!! iex s) ,(drop-is (is-a 3) `(mEqTrd ,(is-i 3) (opsSym (Lsyl ltkSuc ,(nat-j 3)))) refl
										`(Lsyl (ll_dropNextAt ,V ,V ,V ,(tset '(2 v . s))) (iand ,(nat-j 3) ,(snd 'anr)))))))))))))

		(def F local ltkFramed ((A M R class) (dummy c set)) wff #"E. c (ll_takes A (ll_count u1 M) c /\ ll_restFrame A M R c)")
		(theorem F ltkFramedI ((A M R class) (bound c set)) #"(E. c (ll_takes A (ll_count u1 M) c /\ ll_restFrame A M R c)) -> ltkFramed A M R" 'Lid)
		(theorem F ltkFramedE ((A M R class) (bound c set)) #"ltkFramed A M R -> E. c (ll_takes A (ll_count u1 M) c /\ ll_restFrame A M R c)" 'Lid)
		(theorem F ltkFrameI ((A M R C class) (bound i v t set))
			#"ll_drop C (ms M) lm_nil /\ A. i A. v A. t (ll_drop C i (lm_pair v t) -> ll_restItem A M R i v) -> ll_restFrame A M R C" 'Lid)
		(define (framed drop item) `(Lsyl (!! ltkFrameI i v t) (iand ,drop (!! iald i (!! iald v (!! iald t (exp ,item)))))))
		(define head (λ (k a) (str "ll_drop " a " " k " r -> ltkFramed " a " " k " r")))
		(define F (every F 'ltkHead '(r) '(a) head))
		(theorem F ltkHead0 ((r a set) (bound c n i v t w b j s u set)) (head "mz" "a")
			`(Lsyl (!! ltkFramedI c) (!! xPut c ,(tset '(2 r . (0 . 0)))
				,(note `(Lsyl (ltkZeroAt ,V ,V) anl)
					`(iand (!! opsUse n (La1i ,(tset '(1 . 0))) ,(takes-as 'mpbid refl 'anr refl
							`(Lsyl ltkTakesAll (iand anr (mEqTrd ,(at 3 1) (Lsyl ltkPairC (iand ,(at 3 2) ,refl)))))))
						,(framed (drop-is (at 2 1) refl refl `(Lsyl (ll_dropNextAt ,V ,nil ,(num 0) ,nil) (iand ,nat-0 (La1i (ll_dropFirstAt ,nil)))))
							`(Lsyl (!! ltkItem0 w b j s u) (iand (iand ,(at 3 2) ,(at 3 1)) anr))))))))
		(theorem F ltkHeadS ((r a k set) (bound w b c d i v t u e j s a1 set)) (str "pNat k /\\ ltkHeadAll r k -> (" (head "(ms k)" "a") ")")
			(let ((natural (λ (d) `(Lsyl ,nat-k ,(up d)))))
				`(exp ,(rest V V nat-k 'anr
					(uses '(c) `(Lsyl (!! ltkFramedE c) (Lmpd ,(snd 'anr) (Lsyl (!! ltkHeadAt a1 ,V) ,(down hyp))))
						`(Lsyl (!! ltkFramedI d) (!! xPut d ,(tset '(2 w . c))
							(iand ,(takes-as 'mpbird (fst (at 3 1)) refl 'anr `(Lsyl (ltkTakesNextAt ,V ,V ,(num 1) ,V ,V) (iand ,(natural 3) ,(fst (at 3 2)))))
								,(framed (drop-is 'anr refl refl `(Lsyl (ll_dropNextAt ,V ,V smMsSet ,nil) (iand (Lsyl pSuccNat ,(natural 3)) (Lsyl ll_restLength ,(snd (at 3 2))))))
									`(Lsyl (!! ltkItemS u e j s) (iand (iand (iand (iand ,(natural 4) ,(fst (at 4 1))) ,(snd (at 4 2))) ,(at 4 3)) anr)))))))))))
		(define F (induct F 'ltkHead '((r set)) '(r) '(a) '(c n i v t w b j0 d u e s a1) #false '(!! ltkHead0 c n i v t w b j0 s u) '(!! ltkHeadS w b c d i v t u e j0 s a1)))
		(theorem F pub ll_takesRest ((a m r set) (bound c set)) #"ll_drop a m r -> E. c (ll_takes a (ll_count u1 m) c /\ ll_restFrame a m r c)"
			(named `(Lsyl (!! ltkFramedE c) (Lmpd Lid (Lsyl (!! ltkHeadAt q1 ,V) (Lsyl (!! ltkHeadOf q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16) (ltkNatAt ,V ,V ,V)))))))

		(def F local ltkWell ((A R N class) (dummy t set)) wff #"pNat N /\ E. t (ll_drop A N t /\ (R = mz -> t = lm_nil))")
		(theorem F ltkWellI ((A R N class) (bound t set)) #"pNat N /\ E. t (ll_drop A N t /\ (R = mz -> t = lm_nil)) -> ltkWell A R N" 'Lid)
		(theorem F ltkWellE ((A R N class) (bound t set)) #"ltkWell A R N -> E. t (pNat N /\ (ll_drop A N t /\ (R = mz -> t = lm_nil)))" '(!! ltkIn t))
		(theorem F ltkWellC ((A B R S N M class)) #"A = B /\ (R = S /\ N = M) -> (ltkWell A R N <-> ltkWell B S M)" (proof (by congr)))
		(def F local ltkSound ((T class) (dummy a r n c set)) wff #"A. a A. r A. n A. c (T = pr a (pr (ll_count r n) c) -> ltkWell a r n)")
		(theorem F ltkSoundC ((T S class)) #"T = S -> (ltkSound T <-> ltkSound S)" (proof (by congr)))
		(def F local ltkSounds ((dummy t set)) class #"{t | ltkSound t}")
		(theorem F ltkSoundIn ((y set)) #"ltkSound y -> y ec. ltkSounds" '(bi2i (ax_mp mEqId (!! indBeta t ltkSoundC))))
		(theorem F ltkSoundOf ((T class) (bound a r n c t set)) #"T e. ltkSounds -> A. a A. r A. n A. c (T = pr a (pr (ll_count r n) c) -> ltkWell a r n)"
			'(!! sx_abE t v ltkSoundC))
		(theorem F ltkSoundOneC ((T A R N C class) (a r n c set))
			#"a = A /\ (r = R /\ (n = N /\ c = C)) -> ((T = pr a (pr (ll_count r n) c) -> ltkWell a r n) <-> (T = pr A (pr (ll_count R N) C) -> ltkWell A R N))" (proof (by congr)))
		(theorem F ltkSoundOne ((a r n c set)) #"pr a (pr (ll_count r n) c) e. ltkSounds -> ltkWell a r n"
			(named `(Lmpd ,refl ,(wits `((q1 ,V) (q2 ,V) (q3 ,V) (q4 ,V))
				`(mpbid (Lsyl ltkSoundOneC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4))))) ,(all-of '(q1 q2 q3 q4) `(Lsyl (!! ltkSoundOf q1 q2 q3 q4 q5) ,(up 4))))))))
		(def F local ltkMade ((A R N class) (dummy v e j set)) wff
			#"((A = lm_nil \/ R = u1) /\ N = mz) \/ E. v E. e E. j (ltkWell e R j /\ (A = lm_pair v e /\ N = pAdd j u1))")
		(theorem F ltkMadeE ((A R N class) (bound v e j set))
			#"ltkMade A R N -> ((A = lm_nil \/ R = u1) /\ N = mz) \/ E. v E. e E. j (ltkWell e R j /\ (A = lm_pair v e /\ N = pAdd j u1))" 'Lid)
		(theorem F ltkMadeStep ((i y a r n c set) (bound z set))
			#"(A. z (z es. i -> z ec. ltkSounds) /\ ltkTakeStep i y) /\ y = pr a (pr (ll_count r n) c) -> ltkMade a r n"
			(proof (by decide ltkWell (same ltkWellC) (through ltkSoundOne) (sets ldrAddSetOf))))
		(theorem F ltkIs0 ((N class)) #"N = mz -> pNat N" (proof (by lia)))
		(theorem F ltkIsNext ((N J class)) #"pNat J /\ N = pAdd J u1 -> pNat N /\ N = ms J" (proof (by lia :cert (#false ((0 1))))))
		(theorem F ltkMadeWell ((a r n set) (bound v e j t set)) #"ltkMade a r n -> ltkWell a r n"
			(split-ex '(!! ltkMadeE v e j)
				`(Lsyl (!! ltkWellI t) (iand (Lsyl ltkIs0 ,(snd 'anr)) (!! xPut t ,V (iand ,(drop-is refl (snd '(Lsyl anr anl)) 'anr '(La1i ll_dropFirst))
					(exp ,(split (fst (at 3 1)) `(mEqTrd ,(at 4 2) anr) `(sylc absurd (La1i ,(ne 0 1)) ,(tr2 '(Lsyl anr anl) 'anr))))))))
				'(v e j)
				(uses '(t) `(Lsyl (!! ltkWellE t) ,(fst 'anr))
					(note `(Lsyl ltkIsNext (iand ,(fst 'anr) ,(snd (snd '(Lsyl anr anl)))))
						`(Lsyl (!! ltkWellI t) (iand ,(fst 'anr) (Lsyl (!! iex t)
							(iand ,(drop-is (fst (snd (at 3 1))) (snd 'anr) refl `(Lsyl ll_dropNext (iand ,(fst (at 3 2)) ,(fst (snd (at 3 2)))))) ,(snd (snd (at 3 2)))))))))))
		(theorem F pub ll_takesCount ((a r n c set) (bound t set)) #"ll_takes a (ll_count r n) c -> E. t (ll_drop a n t /\ (r = mz -> t = lm_nil))"
			(named `(Lsyl (!! eximi t anr) (Lsyl (!! ltkWellE t) (Lsyl ltkSoundOne (!! sx_indInd2 q1 q2 q3 (exp (Lsyl ltkSoundIn (!! iald q4 (!! iald q5 (!! iald q6 (!! iald q7 (exp
				(Lsyl (!! ltkMadeWell q8 q9 q10 q11) (Lsyl (!! ltkMadeStep q3) (iand (iand ,(fst 'anl) (Lsyl (bi1i ltkTakeAt) ,(snd 'anl))) anr))))))))))))))))
))
