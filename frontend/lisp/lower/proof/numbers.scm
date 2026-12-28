# The integer in an object, and the one that the runtime makes of its word
(define-library (frontend lisp lower proof numbers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof kinds) F) frontend/lisp/lower/proof/kinds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/numbers"))
		(import-unit F frontend/lisp/lower/proof/kinds:F)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define number-of #"E. n ((pNat n /\ paLT n u20000000) /\ (V = lp_nat n /\ W = pMul u2 n \/ V = lp_neg n /\ pAdd W (pMul u2 (ms n)) = u80000000))")
		(def F lz_number ((V W class) (dummy n set)) wff number-of)
		(theorem F lzNumberI ((V W class) (bound n set)) (str number-of " -> lz_number V W") 'Lid)
		(theorem F lzNumberE ((V W class) (bound n set)) (str "lz_number V W -> " number-of) 'Lid)

		# -- From an object

		# P says that v is of the kind I of lzNoInt, the end of the context at depth D that it is an integer
		(define (other i d p) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl lzNoInt (iand ,(dis i 9 p) (Lsyl anl (Lsyl anr ,(up d)))))))
		(define (region d) (snd (snd (up d))))
		(theorem F lzSmallCount ((Y V W class) (bound n m set))
			(str "lz_small Y V W -> paLT W u80000000 /\\ (((V = lm_nil \\/ (V = lm_false \\/ V = lp_true)) \\/ (lzAPrim V \\/ lzASym V)) \\/ lz_number V W)")
			`(iand (Lsyl anl (!! lzSmallE n m)) ,(split-ex '(Lsyl anr (!! lzSmallE n m))
				`(orld (orld ,(split 'anr '(orld (Lsyl anl anr)) (split 'anr '(orrd (orld (Lsyl anl anr))) '(orrd (orrd (Lsyl anl anr)))))))
				'(n)
				(split '(Lsyl anr anr)
					`(orld (orrd ,(split 'anr `(orld (Lsyl (!! lzPrimI n) ,(ex '(n) (fst 'anr)))) `(orrd (Lsyl anl (Lsyl (!! lzSymRow m) anr))))))
					`(orrd (Lsyl (!! lzNumberI n) ,(ex '(n) `(iand (iand (Lsyl anl (Lsyl anr anl)) ,(fst 'anr)) ,(snd 'anr)))))))))
		(define (kinds small wide)
			`(Lmpd anl (eord (eord (eord (eord (eord
				(exp ,small)
				(exp ,(other 5 1 (fst 'anr))))
				(exp ,(other 6 1 (fst 'anr))))
				,(case-ex '(s n) (other 7 1 `(Lsyl (!! lzBytesI s) ,(ex '(s) (pth 'anr 'anl 'anl))))))
				,(case-ex '(n b r g) (other 8 1 `(Lsyl (!! lzCloI n b r g) ,(ex '(n b r g) (fst 'anr))))))
				(exp ,wide))))
		(theorem F lzNumberOf ((Y H X W class) (v set) (bound n m s b r g set)) #"lz_kind Y H X v W /\ (lp_isInt v /\ paLT W u80000000) -> lz_number v W"
			(kinds
				(split `(Lsyl anr (Lsyl (!! lzSmallCount n m) anr))
					(split 'anr
						(split 'anr (other 0 4 'anr) (split 'anr (other 1 5 'anr) (other 2 5 'anr)))
						(split 'anr (other 3 4 'anr) (other 4 4 'anr)))
					'anr)
				`(sylc absurd ,(fst (snd '(Lsyl lzWideKind anr))) ,(region 1))))
		(theorem F lzWideOf ((Y H X W class) (v set) (bound n m s b r g set)) #"lz_kind Y H X v W /\ (lp_isInt v /\ ~ paLT W u80000000) -> lz_wide H X v W"
			(kinds `(sylc absurd ,(region 1) (Lsyl anl (Lsyl (!! lzSmallCount n m) anr))) 'anr))
		(define object #"(lz_storeOnce H /\ (lz_rep Y C H x v /\ lz_word H x W))")
		(theorem F pub lz_wordNumber ((Y C H W class) (x v set)) (str object #" /\ (lp_isInt v /\ paLT W u80000000) -> lz_number v W")
			(named '(Lsyl (!! lzNumberOf q1 q2 q3 q4 q5 q6) (iand (Lsyl lz_repKind anl) anr))))
		(theorem F pub lz_wordWide ((Y C H W class) (x v set)) (str object #" /\ (lp_isInt v /\ ~ paLT W u80000000) -> lz_wide H x v W")
			(named '(Lsyl (!! lzWideOf q1 q2 q3 q4 q5 q6) (iand (Lsyl lz_repKind anl) anr))))
		(theorem F lzWideLessC ((n m set)) #"n = m -> (paLT n u20000000 <-> paLT m u20000000)" (proof (by congr)))
		(theorem F lzWideNat ((H X W class) (v a set) (Q wff)) #"lz_wide H X v W /\ (v = lp_nat a /\ paLT a u20000000) -> Q"
			'(:steps (by decide (same lzWideLessC) lz_hasOctets lz_digits lz_isWide lz_weight mem_raw_loadRel)))
		(theorem F lzOctetSmall ((b class)) #"pNat b /\ paLT b word_mod8 -> paLT b u20000000" (proof (by lia :cert ((0 1)))))
		# an octet has the word of a small value
		(theorem F lzOctetNumber ((Y C H W class) (x v set) (bound a b y set)) (str object #" /\ (v = lp_nat a /\ word_below word_mod8 a) -> lz_number v W")
			(let ((nat-a '(word_belowNat (Lsyl anr anr))))
				(split '(La1i em)
					`(Lsyl lz_wordNumber (iand ,(fst 'anl) (iand (Lsyl (!! lzNatInt a b y) (iand (Lsyl ,nat-a anl) ,(pth 'anl 'anr 'anl))) anr)))
					`(Lsyl lzWideNat (iand (Lsyl lz_wordWide (iand ,(fst 'anl) (iand (Lsyl (!! lzNatInt a b y) (iand (Lsyl ,nat-a anl) ,(pth 'anl 'anr 'anl))) anr)))
						(iand ,(pth 'anl 'anr 'anl) (Lsyl lzOctetSmall (iand (Lsyl ,nat-a anl) (Lsyl anr ,(pth 'anl 'anr 'anr))))))))))

		# -- Its number from 0 on

		(theorem F lzTwiceLess ((A B class)) #"(pNat A /\ pNat B) /\ paLT A B -> ~ pMul u2 A = pMul u2 B" (proof (by lia :cert (lt ((0 2))))))
		(define (refuted thm g e) `(Lsyl inot (exp (sylc absurd (Lsyl ,thm ,g) ,e))))
		(theorem F lzTwiceOnce ((A B class)) #"(pNat A /\ pNat B) /\ pMul u2 A = pMul u2 B -> A = B"
			`(Lsyl lzEqual (iand anl (iand ,(refuted 'lzTwiceLess '(iand (Lsyl anl anl) anr) (snd 'anl))
				,(refuted 'lzTwiceLess `(iand (iand ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anl 'anl)) anr) `(opsSym ,(snd 'anl)))))))
		(theorem F lzNatShift ((N class)) #"pNat N /\ paLT N u20000000 -> pNat (pAdd N u20000000) /\ paLT (pAdd N u20000000) u40000000" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzNatSwap ((N class)) #"pNat N -> pAdd N u20000000 = pAdd u20000000 N" (proof (by lia)))
		(theorem F lzNegTwice ((N D Q W class))
			#"(pNat N /\ (pNat D /\ pNat Q)) /\ ((W = pMul u2 Q /\ pAdd W (pMul u2 (ms N)) = u80000000) /\ pAdd (ms N) D = u20000000) -> pMul u2 Q = pMul u2 (pAdd u20000000 D)"
			(proof (by lia :cert ((0 -1) (1 1) (2 -2)))))
		(theorem F lzNegShift ((N D Q class))
			#"(pNat N /\ (pNat D /\ pNat Q)) /\ (Q = pAdd u20000000 D /\ pAdd (ms N) D = u20000000) -> (pNat (pAdd Q u20000000) /\ pAdd Q u20000000 = pAdd u40000000 D) /\ (paLT D u40000000 /\ (paLT Q u40000000 /\ u20000000 = pAdd D (ms N)))"
			(proof (by lia :cert ((#false ((0 1))) (((1 1)) (((0 1) (1 1)) ((1 -1))))))))
		(theorem F lzRemNumC ((X Y S M class)) #"X = Y -> (paRem X M S <-> paRem Y M S)" (proof (by congr)))
		(theorem F lzNumberShift ((V W Q X class) (bound n d set))
			#"lz_number V W /\ ((pNat Q /\ W = pMul u2 Q) /\ (pNat X /\ paRem (pAdd Q u20000000) u40000000 X)) -> paLT Q u40000000 /\ lp_diff V X u20000000"
			(uses '(n) '(Lsyl (!! lzNumberE n) anl)
				(let*
					((q (λ (d) (pth (up d) 'anr 'anl 'anl))) (half (λ (d) (pth (up d) 'anr 'anl 'anr))) (nx (λ (d) (pth (up d) 'anr 'anr 'anl))) (rem (λ (d) (pth (up d) 'anr 'anr 'anr)))
						(n (λ (d) (pth (at d 1) 'anl 'anl))) (less (λ (d) (pth (at d 1) 'anl 'anr)))
						(unique (λ (d a na p) `(Lmpd ,p (Lmpd ,(rem d) (Lmpd ,na (Lmpd ,(nx d) (La1i (ax_mp ,(bkM-nat (expt 2 30)) word_remUnique))))))))
						(small (λ (t) `(Lmpd ,(snd t) (Lmpd ,(fst t) (La1i (ax_mp ,(bkM-nat (expt 2 30)) word_remSmall)))))))
					(split (snd 'anr)
						# Q is n
						(note `(Lsyl lzTwiceOnce (iand (iand ,(q 2) ,(n 2)) (mEqTrd (opsSym ,(half 2)) ,(snd 'anr))))
							(let ((sum `(Lsyl lzNatShift (iand ,(n 3) ,(less 3)))))
								`(iand (mpbird (Lsyl lzLowC anr) (Lsyl lzWider (iand ,(n 3) ,(less 3))))
									(Lsyl (!! lzNatDiff n) (iand (iand ,(n 3) ,(fst (at 3 2))) (iand ,(nat (expt 2 29))
										(mEqTrd ,(unique 3 #f (fst sum) `(mpbird (Lsyl lzRemNumC(Lsyl Taddeq1 anr)) ,(small sum))) (Lsyl lzNatSwap ,(n 3)))))))))
						# Q is 2^29 + d, where n + 1 + d = 2^29
						(uses '(d) `(Lsyl (!! lzLtE d) ,(less 2))
							(note
								(let ((nats `(iand ,(n 3) (iand (Lsyl indNatCv ,(fst 'anr)) ,(q 3)))))
									`(Lsyl lzNegShift (iand ,nats (iand
										(Lsyl lzTwiceOnce (iand (iand ,(q 3) (sylc pAddNat ,(nat (expt 2 29)) (Lsyl indNatCv ,(fst 'anr))))
											(Lsyl lzNegTwice (iand ,nats (iand (iand ,(half 3) ,(snd (at 3 2))) ,(snd 'anr))))))
										,(snd 'anr)))))
								(let ((d `(Lsyl indNatCv ,(fst (at 4 3)))))
									`(iand ,(pth 'anr 'anr 'anr 'anl)
										(Lsyl (!! lzNegDiff n) (iand (iand ,(n 4) ,(fst (at 4 2))) (iand ,(nx 4)
											(mEqTrd ,(pth 'anr 'anr 'anr 'anr) (Lsyl Taddeq1 (opsSym
												,(unique 4 #f d `(Lsyl lzHighRem (iand (iand ,(pth 'anr 'anl 'anl) ,d) (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr 'anl)))))))))))))))))))
		(theorem F pub lz_numberShift ((V W Q X class))
			#"lz_number V W /\ ((pNat Q /\ W = pMul u2 Q) /\ (pNat X /\ paRem (pAdd Q u20000000) u40000000 X)) -> paLT Q u40000000 /\ lp_diff V X u20000000"
			(named 'lzNumberShift))
))
