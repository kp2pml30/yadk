# Which symbol a word is
(define-library (frontend lisp lower proof symbols)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(only (frontend sx baseline proof blocks) number-text)
		(prefix (only (frontend lisp lower proof kinds) F) frontend/lisp/lower/proof/kinds:)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/symbols"))
		(import-unit F frontend/lisp/lower/proof/kinds:F)
		(import-unit F frontend/lisp/lower/proof/linked:F)

		# -- The word of a symbol

		(theorem F lzSymConst ((v a set) (Q wff)) #"(v = lm_nil \/ (v = lm_false \/ v = lp_true)) /\ v = lp_sym a -> Q" '(:steps (by decide)))
		(theorem F lzSymPrim ((v a n set) (Q wff)) #"v = lm_prim n /\ v = lp_sym a -> Q" '(:steps (by decide)))
		(theorem F lzSymInt ((v a n set) (Q wff)) #"(v = lp_nat n \/ v = lp_neg n) /\ v = lp_sym a -> Q" '(:steps (by decide)))
		(theorem F lzSymSame ((v a m set)) #"v = lp_sym m /\ v = lp_sym a -> m = a" '(:steps (by decide)))
		(theorem F lzSymPair ((v a set) (Q wff)) #"lz_aPair v /\ v = lp_sym a -> Q" '(:steps (by decide)))
		(theorem F lzSymTyped ((v a set) (Q wff)) #"lz_aTyped v /\ v = lp_sym a -> Q" '(:steps (by decide)))
		(theorem F lzSymBytes ((v a s set) (Q wff)) #"v = lp_bytes s /\ v = lp_sym a -> Q" '(:steps (by decide)))
		(theorem F lzSymClo ((v a n b r g set) (Q wff)) #"v = lm_clo n b r g /\ v = lp_sym a -> Q" '(:steps (by decide)))
		(theorem F lzSymWide ((H X W class) (v a set) (Q wff)) #"lz_wide H X v W /\ v = lp_sym a -> Q" '(:steps (by decide lz_hasOctets lz_digits lz_isWide lz_weight mem_raw_loadRel)))
		(theorem F lzNumC ((Y N class) (m a set)) #"m = a -> (pr m N e. Y <-> pr a N e. Y)" (proof (by congr)))
		(theorem F lzSymCase ((Y W N class) (v a set) (bound m set))
			#"v = lp_sym a -> (E. m ((v = lp_sym m /\ pr m N e. Y) /\ W = pAdd (pMul u8 N) u1)) -> pr a N e. Y /\ W = pAdd (pMul u8 N) u1"
			(case-ex '(m) `(iand (mpbid (Lsyl lzNumC (Lsyl lzSymSame (iand ,(pth 'anr 'anl 'anl) anl))) ,(pth 'anr 'anl 'anr)) ,(snd 'anr))))
		(define row #"E. n (pNat n /\ (pr a n e. Y /\ W = pAdd (pMul u8 n) u1))")
		(theorem F lzSymSmall ((Y W class) (v a set) (bound n m set)) (str "lz_small Y v W /\\ v = lp_sym a -> " row)
			(let ((is (λ (d) (snd (up d)))))
				(el2 (snd '(Lsyl (!! lzSmallE n m) anl))
					`(exp (Lsyl lzSymConst (iand ,(split 'anr `(orld ,(fst 'anr)) (split 'anr `(orrd (orld ,(fst 'anr))) `(orrd (orrd ,(fst 'anr))))) ,(is 1))))
					(im-ex '(n) `(iand ,(fst 'anr) ,(split (snd 'anr)
						(split 'anr
							`(Lsyl lzSymPrim (iand ,(fst 'anr) ,(is 3)))
							`(Lmpd anr (Lsyl (!! lzSymCase m) ,(is 3))))
						`(Lsyl lzSymInt (iand ,(split (snd 'anr) `(orld ,(fst 'anr)) `(orrd ,(fst 'anr))) ,(is 2)))))))))
		(define object "(lz_storeOnce H /\\ (lz_rep Y C H x v /\\ lz_word H x W))")
		(theorem F lzSymWord ((Y C H W class) (x v a set) (bound n m s c b r g set)) (str object " /\\ v = lp_sym a -> " row)
			(let ((is (snd 'anl)) (no (λ (thm) `(exp (Lsyl ,thm (iand ,(fst 'anr) ,(snd 'anl)))))))
				`(Lmpd (Lsyl lz_repKind anl) (eord (eord (eord (eord (eord
					(exp (Lsyl (!! lzSymSmall n m) (iand anr ,is))) ,(no 'lzSymPair)) ,(no 'lzSymTyped))
					,(case-ex '(s c) `(Lsyl lzSymBytes (iand ,(pth 'anr 'anl 'anl) ,is))))
					,(case-ex '(c b r g)`(Lsyl lzSymClo (iand ,(fst 'anr) ,is)))) (exp (Lsyl lzSymWide (iand anr ,is)))))))

		# -- The symbol with the number K

		(theorem F lzOneNumberAt ((Y class) (bound m n k set)) #"lz_oneNumber Y -> pr m n e. Y /\ pr m k e. Y -> n = k" (all-of '(m n k) 'Lid))
		(theorem F lzNumberC ((Y K class) (m k set)) #"k = K -> (pr m k e. Y <-> pr m K e. Y)" (proof (by congr)))
		(theorem F lzNumberIs ((Y K class) (bound m n k set)) #"lz_oneNumber Y /\ (pNat K /\ (pr m n e. Y /\ pr m K e. Y)) -> n = K"
			`(!! opsUse k (Lsyl abpD_natSet ,(fst 'anr))
				(mEqTrd (Lmpd (iand ,(pth 'anl 'anr 'anr 'anl) (mpbird (Lsyl lzNumberC anr) ,(pth 'anl 'anr 'anr 'anr))) (Lsyl (!! lzOneNumberAt m n k) ,(fst 'anl))) anr)))
		(theorem F lzEighthsLess ((N K class)) #"(pNat N /\ pNat K) /\ paLT N K -> ~ pAdd (pMul u8 N) u1 = pAdd (pMul u8 K) u1" (proof (by lia :cert (lt ((0 8))))))
		(theorem F lzEighths ((N K class)) #"(pNat N /\ pNat K) /\ pAdd (pMul u8 N) u1 = pAdd (pMul u8 K) u1 -> N = K"
			(let ((no (λ (nats eq) `(Lsyl inot (exp (sylc absurd (Lsyl lzEighthsLess (iand ,nats anr)) ,eq))))))
				`(Lsyl lzEqual (iand anl (iand ,(no (fst 'anl) (snd 'anl)) ,(no `(iand ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anl 'anl)) `(opsSym ,(snd 'anl))))))))
		(theorem F lzEighthLow ((W K class)) #"(pNat K /\ paLT K u10000000) /\ W = pAdd (pMul u8 K) u1 -> paLT W u80000000" (proof (by lia :cert ((0 1) (1 8)))))
		(theorem F lzEighthC ((K class) (n set)) #"n = K -> pAdd (pMul u8 n) u1 = pAdd (pMul u8 K) u1" (proof (by congr)))
		(theorem F lzHasNumberE ((Y N K class) (bound m set)) #"lz_isNamed Y N K -> E. m (N = lp_sym m /\ pr m K e. Y)" 'Lid)
		(define given (str #"((lz_oneName Y /\ lz_oneNumber Y) /\ (lz_isNamed Y N K /\ (pNat K /\ paLT K u10000000))) /\ " object))
		(theorem F lzWordNamed ((Y C H W N K class) (x v set) (bound m a n s c b r g k set)) (str given " -> (W = pAdd (pMul u8 K) u1 <-> v = N)")
			(let*
				((q (λ (d . steps) (apply pth (cons (up d) steps))))
					(natK (λ (d) (q d 'anl 'anr 'anr 'anl))) (obj (λ (d) (q d 'anr)))
					(rem `(Lsyl lzRemsSym (iand ,(natK 2) anr))))
				(uses '(m) `(Lsyl (!! lzHasNumberE m) ,(pth 'anl 'anr 'anl))
					`(ibid
						(exp ,(uses '(a) `(mpbid (Lsyl (!! lz_wordSymbol a) (iand ,(obj 2) (iand (La1i ,(bkM-nat 1)) (iand (Lsyl lzEighthLow (iand ,(q 2 'anl 'anr 'anr) anr)) ,(snd rem))))) ,refl)
							(uses '(n) `(Lsyl (!! lzSymWord n m s c b r g) (iand ,(obj 3) anr))
								(let ((same `(Lsyl lzEighths (iand (iand ,(fst 'anr) ,(natK 4)) (mEqTrd (opsSym ,(snd (snd 'anr))) ,(at 4 2))))))
									`(mEqTrd ,(at 4 3) (mEqTrd
										(Lsyl lzSymC (Lmpd (iand ,(fst (snd 'anr)) (mpbird (Lsyl lzNumberC ,same) ,(snd (at 4 1)))) (Lsyl (!! lzOneAt a m n) ,(q 4 'anl 'anl 'anl))))
										(opsSym ,(fst (at 4 1)))))))))
						(exp ,(uses '(n) `(Lsyl (!! lzSymWord n a s c b r g) (iand ,(obj 2) (mEqTrd anr ,(fst (at 2 1)))))
							`(mEqTrd ,(snd (snd 'anr)) (Lsyl lzEighthC (Lsyl (!! lzNumberIs m n k) (iand ,(q 3 'anl 'anl 'anr)
								(iand ,(natK 3) (iand ,(fst (snd 'anr)) ,(snd (at 3 1))))))))))))))
		(theorem F pub lz_wordNamed ((Y C H W N K class) (x v set)) (str given " -> (W = pAdd (pMul u8 K) u1 <-> v = N)") '(!! lzWordNamed m a n s c b r g k))

		# -- The names that the runner knows

		(theorem F lzWordIsC ((W A B class) (P wff)) #"A = B -> ((W = A <-> P) <-> (W = B <-> P))" (proof (by congr)))
		(define (word-stmt k name) (str "lz_namesOf Y /\\ " object " -> (W = " (number-text (+ (* 8 k) 1)) " <-> v = " name ")"))
		(define (eighth k) (str "pAdd (pMul u8 " (number-text k) ") u1 = " (number-text (+ (* 8 k) 1))))
		# the symbol K, by AT and the path STEPS in the names
		(define (word-of k at . steps)
			`(mpbid (La1i (ax_mp ,at lzWordIsC)) (Lsyl lz_wordNamed (iand (iand ,(pth 'anl 'anl) (iand ,(apply pth (ilist 'anl 'anr steps)) (La1i (iani ,(bkM-nat k) ,(bkM-lt k #x10000000))))) anr))))
		(theorem F lzNo1 () (eighth 1) (proof (by lia)))
		(theorem F lzNo2 () (eighth 2) (proof (by lia)))
		(theorem F lzNo3 () (eighth 3) (proof (by lia)))
		(theorem F lzNo4 () (eighth 4) (proof (by lia)))
		(theorem F lzNo5 () (eighth 5) (proof (by lia)))
		(theorem F lzNo6 () (eighth 6) (proof (by lia)))
		(theorem F pub lz_wordPure ((Y C H W class) (x v set)) (word-stmt 1 "ln_pure") (word-of 1 'lzNo1 'anl 'anr))
		(theorem F pub lz_wordBind ((Y C H W class) (x v set)) (word-stmt 2 "ln_bind") (word-of 2 'lzNo2 'anr 'anl 'anl))
		(theorem F pub lz_wordOp ((Y C H W class) (x v set)) (word-stmt 3 "ln_op") (word-of 3 'lzNo3 'anr 'anl 'anr))
		(theorem F pub lz_wordWrite ((Y C H W class) (x v set)) (word-stmt 4 "ln_write") (word-of 4 'lzNo4 'anr 'anr 'anl))
		(theorem F pub lz_wordRead ((Y C H W class) (x v set)) (word-stmt 5 "ln_read") (word-of 5 'lzNo5 'anr 'anr 'anr 'anl))
		(theorem F pub lz_wordFail ((Y C H W class) (x v set)) (word-stmt 6 "ln_fail") (word-of 6 'lzNo6 'anr 'anr 'anr 'anr))
		))
