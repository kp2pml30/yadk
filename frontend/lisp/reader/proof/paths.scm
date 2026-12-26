# A word of the tree and its characters: each has 1 of the other
(define-library (frontend lisp reader proof paths)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(prefix (only (frontend lisp reader proof spells) F) frontend/lisp/reader/proof/spells:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/paths"))
		(import-unit F frontend/lisp/reader/proof/spells:F)

		# -- 4 digits of an octet
		(define one-digit #"((lrt_digit I /\ lrt_digit P) /\ (pNat A /\ pNat B)) /\ pAdd I (pMul u4 A) = pAdd P (pMul u4 B) -> ")
		(theorem F lrnDigitFar ((I A P B class)) #"((pNat I /\ pNat P) /\ (pNat A /\ paLT A B)) /\ pAdd I (pMul u4 A) = pAdd P (pMul u4 B) -> ~ paLT I u4" (proof (by lia :cert ((1 4) (0 -1)))))
		(theorem F lrnDigitClash ((I A P B class)) #"(((lrt_digit I /\ lrt_digit P) /\ (pNat A /\ pNat B)) /\ pAdd I (pMul u4 A) = pAdd P (pMul u4 B)) /\ paLT A B -> A = B"
			(let ((ds (fst (fst 'anl))))
				`(sylc absurd (Lsyl lrnDigitFar (iand (iand (iand ,(fst (fst ds)) ,(fst (snd ds))) (iand ,(fst (snd (fst 'anl))) anr)) ,(snd 'anl))) ,(snd (fst ds)))))
		(theorem F lrnDigitUpper ((I A P B class)) (str one-digit "A = B")
			(let ((swapped `(iand (iand (iand ,(snd (fst (fst 'anl))) ,(fst (fst (fst 'anl)))) (iand ,(snd (snd (fst 'anl))) ,(fst (snd (fst 'anl))))) ,(sym (snd 'anl)))))
				(cases* `(sylc sxn_tri ,(snd (snd 'anl)) ,(fst (snd 'anl)))
					(cases* 'anr 'anr `(Lsyl lrnDigitClash (iand ,(up 2) anr)))
					(sym `(Lsyl lrnDigitClash (iand ,swapped anr))))))
		(theorem F lrnDigitLower ((I P A B class)) #"((lrt_digit I /\ lrt_digit P) /\ (pNat A /\ A = B)) /\ pAdd I (pMul u4 A) = pAdd P (pMul u4 B) -> I = P" (proof (by lia :cert ((1 1) (0 -4)))))
		(theorem F lrnDigitOne ((I A P B class)) (str one-digit "I = P /\\ A = B")
			`(iand (Lsyl lrnDigitLower (iand (iand ,(fst 'anl) (iand ,(fst (snd 'anl)) lrnDigitUpper)) anr)) lrnDigitUpper))
		(theorem F lrnSumNat ((I A class)) #"pNat I /\ pNat A -> pNat (pAdd I (pMul u4 A))" (proof (by lia)))
		(theorem F lrnDigitsOne ((I J K L P Q R S class))
			(flat #"((((lrt_digit I /\ lrt_digit J) /\ (lrt_digit K /\ lrt_digit L)) /\ ((lrt_digit P /\ lrt_digit Q) /\ (lrt_digit R /\ lrt_digit S))) /\
				pAdd I (pMul u4 (pAdd J (pMul u4 (pAdd K (pMul u4 L))))) = pAdd P (pMul u4 (pAdd Q (pMul u4 (pAdd R (pMul u4 S)))))) ->
				(I = P /\ J = Q) /\ (K = R /\ L = S)")
			(let* ((level (λ (is more e) `(Lsyl lrnDigitOne (iand (iand ,is ,more) ,e))))
					(ds (fst 'anl)) (es (snd 'anl)) (sum (λ (r) `(Lsyl lrnSumNat ,r)))
					(d1 (fst (fst ds))) (d2 (snd (fst ds))) (d3 (fst (snd ds))) (d4 (snd (snd ds)))
					(e1 (fst (fst es))) (e2 (snd (fst es))) (e3 (fst (snd es))) (e4 (snd (snd es)))
					(n (λ (d) (fst d)))
					(low (λ (d x) (sum `(iand ,(n d) ,x))))
					(one (level `(iand ,d1 ,e1) `(iand ,(low d2 (low d3 (n d4))) ,(low e2 (low e3 (n e4)))) 'anr))
					(two (level `(iand ,d2 ,e2) `(iand ,(low d3 (n d4)) ,(low e3 (n e4))) (snd one)))
					(three (level `(iand ,d3 ,e3) `(iand ,(n d4) ,(n e4)) (snd two))))
				`(iand (iand ,(fst one) ,(fst two)) ,three)))
		(theorem F lrnDigitsC ((W I J K L P Q R S class)) #"(I = P /\ J = Q) /\ (K = R /\ L = S) -> pr (pr (pr (pr W I) J) K) L = pr (pr (pr (pr W P) Q) R) S" (proof (by congr)))
		(def F local lrnFourAt ((W B V I J K L class)) wff
			(flat #"((lrt_digit I /\ lrt_digit J) /\ (lrt_digit K /\ lrt_digit L)) /\
				(B = pAdd I (pMul u4 (pAdd J (pMul u4 (pAdd K (pMul u4 L))))) /\ V = pr (pr (pr (pr W I) J) K) L)"))
		(theorem F lrnFoursOne ((W B V U I J K L P Q R S class)) #"lrnFourAt W B V I J K L /\ lrnFourAt W B U P Q R S -> V = U"
			(tr (snd (snd 'anl)) (tr `(Lsyl lrnDigitsC (Lsyl lrnDigitsOne (iand (iand ,(fst 'anl) ,(fst 'anr)) ,(tr (sym (fst (snd 'anl))) (fst (snd 'anr))))))
				(sym (snd (snd 'anr))))))
		(theorem F pub lrn_fourOne ((w b v u set)) #"lrn_four w b v /\ lrn_four w b u -> v = u"
			(open 'anl (list '(i j k l) (open (snd (up 1)) (list '(p q r s) `(Lsyl lrnFoursOne (iand ,(snd (up 1)) anr)))))))
		(theorem F pub lrn_fourBack ((w b v x d set)) #"lrn_four w b v /\ lrn_four x d v -> w = x /\ b = d" '(:steps (by decide lrt_digit)))

		# -- The last step of a path
		(def F local lrnLast ((V K class) (dummy x c m set)) wff
			#"(V = mz /\ K = lm_nil) \/ E. x E. c E. m ((lrn_four x c V /\ lrn_spells mz x m) /\ K = lm_pair (lp_nat c) m)")
		(theorem F lrnSpellOut ((a w l set)) #"pr w l e. sxuOf (lrn_spellRule a) -> lrn_spells a w l" 'sxuOfAt)
		(theorem F lrnLastFourStep ((v k i z set) (bound u set))
			#"(A. u (u es. i -> u ec. sxuOf (lrn_spellRule mz)) /\ lrn_spellEdge mz i z) /\ z = pr v k -> lrnLast v k"
			'(:steps (by decide lrn_four lrn_spells (through lrnSpellOut) (same lrnFourC lrnSpellsC))))
		(theorem F lrnLastOf ((v k set)) #"lrn_spells mz v k -> lrnLast v k"
			'(!! sxuInv z i u lrnSpellMono (Lsyl (!! lrnLastFourStep u) (anim1 (anim2 (bi1i lrnSpellAt))))))

		(theorem F lrnLastC ((V K X L class)) #"V = X /\ K = L -> (lrnLast V K <-> lrnLast X L)" (proof (by congr)))
		(define nil-set (tset '(0 . 0)))
		(define pair-set (tset '(2 (8 . b) . l)))
		(theorem F lrnLastPair ((v b l set)) #"lrn_spells mz v (lm_pair (lp_nat b) l) -> lrnLast v (lm_pair (lp_nat b) l)"
			`(!! opsUse k1 (La1i ,pair-set) (mpbid (Lsyl lrnLastC (iand ,refl anr)) (Lsyl lrnLastOf (mpbird (Lsyl lrnSpellsC (iand ,refl anr)) anl)))))
		(theorem F lrnFourRoot ((w b v set)) #"lrn_four w b v /\ v = mz -> ~ v = v" '(:steps (by decide lrt_digit)))
		(theorem F lrnPairC ((B L C M class)) #"B = C /\ L = M -> lm_pair (lp_nat B) L = lm_pair (lp_nat C) M" (proof (by congr)))
		(theorem F lrnPairBack ((b l c m set)) #"lm_pair (lp_nat b) l = lm_pair (lp_nat c) m -> b = c /\ l = m" '(:steps (by decide)))
		(theorem F lrnPairNot ((b l set)) #"lm_pair (lp_nat b) l = lm_nil -> ~ l = l" '(:steps (by decide)))

		# -- 1 word of characters for a word of the tree
		(define tuple (λ (vs) (str "pr " (car vs) " " (cadr vs))))
		(def F local lrnOnlyAt ((W L K class)) wff #"lrn_spells mz W K -> K = L")
		(def F local lrnOnly ((W L class) (dummy k set)) wff #"A. k lrnOnlyAt W L k")
		(theorem F lrnOnlyAtC ((W L K M class)) #"K = M -> (lrnOnlyAt W L K <-> lrnOnlyAt W L M)" (proof (by congr)))
		(theorem F lrnOnlyC ((W L X K class)) #"W = X /\ L = K -> (lrnOnly W L <-> lrnOnly X K)" (proof (by congr)))
		(theorem F lrnOnlyUse ((W L class) (k set)) #"lrnOnly W L -> lrnOnlyAt W L k" (use-all '(k1) '(k) 'lrnOnlyAtC))
		(theorem F lrnOnlyNilAt ((w l k set)) #"(w = mz /\ l = lm_nil) /\ lrnLast w k -> k = l"
			(open 'anr
				(list '() (tr (snd 'anr) (sym (snd (fst (up 1))))))
				(list '(x c m) `(sylc absurd (Lsyl lrnFourRoot (iand ,(fst (fst 'anr)) ,(fst (fst (up 1))))) ,refl))))
		(theorem F lrnOnlyNilOf ((w l set)) #"w = mz /\ l = lm_nil -> lrnOnly w l" '(!! iald k (exp (Lsyl lrnOnlyNilAt (anim2 lrnLastOf)))))
		(theorem F lrnOnlyNil () #"lrnOnly mz lm_nil"
			`(ax_mp tru (!! opsUse w (La1i ,(num-set 0)) (!! opsUse l (La1i ,nil-set) (mpbid (Lsyl lrnOnlyC (iand ,(at 2 1) anr)) (Lsyl lrnOnlyNilOf (iand ,(at 2 1) anr)))))))
		(theorem F lrnOnlyMoreAt ((w b v l k set)) #"(lrn_four w b v /\ lrnOnly w l) /\ lrnLast v k -> k = lm_pair (lp_nat b) l"
			(let ((back `(Lsyl lrn_fourBack (iand ,(fst (fst (up 1))) ,(fst (fst 'anr))))))
				(open 'anr
					(list '() `(sylc absurd (Lsyl lrnFourRoot (iand ,(fst (fst (up 1))) ,(fst 'anr))) ,refl))
					(list '(x c m)
						(tr (snd 'anr) `(Lsyl lrnPairC (iand ,(sym (snd back))
							(Lmpd (mpbird (Lsyl lrnSpellsC (iand ,(fst back) ,refl)) ,(snd (fst 'anr))) (Lsyl lrnOnlyUse ,(snd (fst (up 1))))))))))))
		(theorem F lrnOnlyMore ((w b v l set)) #"lrn_four w b v /\ lrnOnly w l -> lrnOnly v (lm_pair (lp_nat b) l)"
			'(!! iald k (exp (Lsyl lrnOnlyMoreAt (anim2 lrnLastOf)))))
		(define only (λ (vs) (str "lrnOnly " (car vs) " " (cadr vs))))
		(define F (with-class F "lrnOne" '() '(w l) tuple '(w . l) only))
		(theorem F lrnOneStep ((i y w l set) (bound z set)) #"(A. z (z es. i -> z ec. lrnOneAll) /\ lrn_spellEdge mz i y) /\ y = pr w l -> lrnOnly w l"
			'(:steps (by decide lrn_four lrnOnly lrnOneAll (through lrnOneUse lrnOnlyMore) (back lrnOnlyNil) (same lrnOnlyC lrnFourC))))
		(define F (in-class F "lrnOne" '() '(w l) tuple only "lrn_spellRule mz" 'lrnSpellAt))
		(theorem F pub lrn_spellsSame ((w l k set)) #"lrn_spells mz w l /\ lrn_spells mz w k -> k = l"
			'(Lmpd anr (Lsyl lrnOnlyUse (Lsyl lrnOneEach anl))))

		# -- 1 word of the tree for these characters
		(def F local lrnSoleAt ((W L V class)) wff #"lrn_spells mz V L -> V = W")
		(def F local lrnSole ((W L class) (dummy v set)) wff #"A. v lrnSoleAt W L v")
		(theorem F lrnSoleAtC ((W L V X class)) #"V = X -> (lrnSoleAt W L V <-> lrnSoleAt W L X)" (proof (by congr)))
		(theorem F lrnSoleC ((W L X K class)) #"W = X /\ L = K -> (lrnSole W L <-> lrnSole X K)" (proof (by congr)))
		(theorem F lrnSoleUse ((W L class) (v set)) #"lrnSole W L -> lrnSoleAt W L v" (use-all '(v1) '(v) 'lrnSoleAtC))
		(theorem F lrnSoleNilAt ((w l v set)) #"(w = mz /\ l = lm_nil) /\ lrnLast v l -> v = w"
			(open 'anr
				(list '() (tr (fst 'anr) (sym (fst (fst (up 1))))))
				(list '(x c m) `(sylc absurd (Lsyl lrnPairNot ,(tr (sym (snd 'anr)) (snd (fst (up 1))))) ,refl))))
		(theorem F lrnSoleNilOf ((w l set)) #"w = mz /\ l = lm_nil -> lrnSole w l" '(!! iald v (exp (Lsyl lrnSoleNilAt (anim2 lrnLastOf)))))
		(theorem F lrnSoleNil () #"lrnSole mz lm_nil"
			`(ax_mp tru (!! opsUse w (La1i ,(num-set 0)) (!! opsUse l (La1i ,nil-set) (mpbid (Lsyl lrnSoleC (iand ,(at 2 1) anr)) (Lsyl lrnSoleNilOf (iand ,(at 2 1) anr)))))))
		(theorem F lrnFourOver ((W B V X C class)) #"W = X /\ B = C -> (lrn_four W B V <-> lrn_four X C V)" (proof (by congr)))
		(theorem F lrnSoleMoreAt ((w b v l u set)) #"(lrn_four w b v /\ lrnSole w l) /\ lrnLast u (lm_pair (lp_nat b) l) -> u = v"
			(let* ((back `(Lsyl lrnPairBack ,(snd 'anr)))
					(same `(Lmpd (mpbird (Lsyl lrnSpellsC (iand ,refl ,(snd back))) ,(snd (fst 'anr))) (Lsyl lrnSoleUse ,(snd (fst (up 1)))))))
				(open 'anr
					(list '() `(sylc absurd (Lsyl lrnPairNot ,(snd 'anr)) ,refl))
					(list '(x c m) `(Lsyl lrn_fourOne (iand (mpbid (Lsyl lrnFourOver (iand ,same ,(sym (fst back)))) ,(fst (fst 'anr))) ,(fst (fst (up 1)))))))))
		(theorem F lrnSoleMore ((w b v l set)) #"lrn_four w b v /\ lrnSole w l -> lrnSole v (lm_pair (lp_nat b) l)"
			'(!! iald u (exp (Lsyl lrnSoleMoreAt (anim2 lrnLastPair)))))
		(define sole (λ (vs) (str "lrnSole " (car vs) " " (cadr vs))))
		(define F (with-class F "lrnBut" '() '(w l) tuple '(w . l) sole))
		(theorem F lrnButStep ((i y w l set) (bound z set)) #"(A. z (z es. i -> z ec. lrnButAll) /\ lrn_spellEdge mz i y) /\ y = pr w l -> lrnSole w l"
			'(:steps (by decide lrn_four lrnSole lrnButAll (through lrnButUse lrnSoleMore) (back lrnSoleNil) (same lrnSoleC lrnFourC))))
		(define F (in-class F "lrnBut" '() '(w l) tuple sole "lrn_spellRule mz" 'lrnSpellAt))
		(theorem F pub lrn_spellsApart ((w v l set)) #"lrn_spells mz w l /\ lrn_spells mz v l -> v = w"
			'(Lmpd anr (Lsyl lrnSoleUse (Lsyl lrnButEach anl))))
))
