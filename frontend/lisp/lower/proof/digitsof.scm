# The number that the first digits of an object have
(define-library (frontend lisp lower proof digitsof)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend lisp dialect every) every induct)
		(prefix (only (backend object proof leword) F) backend/object/proof/leword:)
		(prefix (only (frontend lisp lower proof digits) F) frontend/lisp/lower/proof/digits:)
		(prefix (only (frontend lisp lower proof digitat) F) frontend/lisp/lower/proof/digitat:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digitsof"))
		(import-unit F frontend/lisp/lower/proof/digitat:F)
		(import-unit F frontend/lisp/lower/proof/digits:F)
		(import-unit F backend/object/proof/leword:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (eqs p) `(Lsyl (bi1i mSetEq) ,p))
		(define (set-of p) `(Lsyl abpD_natSet ,p))
		(define (sym p) `(opsSym ,p))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))

		(def F lz_weight ((N class)) class "word_pow lz_base N")
		(define step-text #"E. k E. x E. c ((s = pr k x /\ t = pr (ms k) (pAdd x (pMul c (lz_weight k)))) /\ (pNat x /\ lz_digitAt D k c))")
		(def F lz_digitStep ((D class) (dummy s t k x c set)) class (str "relationClass s t (" step-text ")"))
		(define fold-text #"E. z E. n E. v (((z = pr mz mz /\ n = N) /\ v = pr N X) /\ foldVal z (lz_digitStep D) n v)")
		(def F lz_digitFold ((D N X class) (dummy z n v set)) wff fold-text)
		(def F lz_digits ((D N X class)) wff #"(pNat N /\ pNat X) /\ lz_digitFold D N X")
		(theorem F lzSomeFoldE ((D N X class) (bound z n v set)) (str "lz_digitFold D N X -> " fold-text) 'Lid)
		(theorem F lzSomeFold ((D N X class) (bound z n v set)) (str fold-text " -> lz_digitFold D N X") 'Lid)
		(def F local lzStepIs ((D S T class) (dummy k x c set)) wff #"E. k E. x E. c ((S = pr k x /\ T = pr (ms k) (pAdd x (pMul c (lz_weight k)))) /\ (pNat x /\ lz_digitAt D k c))")
		(theorem F lzStepIsC ((D S T A B class)) #"S = A /\ T = B -> (lzStepIs D S T <-> lzStepIs D A B)" (proof (by congr)))
		(theorem F lzStepIsE ((D S T class) (bound k x c set)) #"lzStepIs D S T -> E. k E. x E. c ((S = pr k x /\ T = pr (ms k) (pAdd x (pMul c (lz_weight k)))) /\ (pNat x /\ lz_digitAt D k c))" 'Lid)
		(theorem F lzStepIsI ((D S T class) (bound k x c set)) #"E. k E. x E. c ((S = pr k x /\ T = pr (ms k) (pAdd x (pMul c (lz_weight k)))) /\ (pNat x /\ lz_digitAt D k c)) -> lzStepIs D S T" 'Lid)
		(theorem F lzDigitStepAt ((D class) (s t set)) #"iterEdge s t (lz_digitStep D) <-> lzStepIs D s t"
			(with-dummies (d1 d2 d3) '(!! relationAt a1 b1 (exp (Lsyl lzStepIsC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))

		# -- The numbers

		(theorem F lzBaseNat () "pNat lz_base" (named (bkM-nat (expt 2 32))))
		(theorem F lzWeightC ((N M class)) #"N = M -> lz_weight N = lz_weight M" (named 'word_powIdx))
		(theorem F lzWeightNat ((N class)) "pNat (lz_weight N)" (named 'word_powNat))
		(theorem F lzWeightNone () "lz_weight mz = ms mz" (named '(ax_mp lzBaseNat word_powZero)))
		(theorem F lzWeightNext ((N class)) "pNat N -> lz_weight (ms N) = pMul (lz_weight N) lz_base" (named '(ax_mp lzBaseNat word_powSucc)))
		(theorem F lzWeightAdd ((M N class)) #"pNat M /\ pNat N -> lz_weight (pAdd M N) = pMul (lz_weight M) (lz_weight N)"
			(named '(Lmpd anr (Lmpd anl (La1i (ax_mp lzBaseNat word_powAdd))))))
		(define (times a b) `(sylc pMulNat ,a ,b))
		(define (plus a b) `(sylc pAddNat ,a ,b))
		(theorem F lzSumOfC ((A B C D class)) #"A = B /\ C = D -> pAdd A C = pAdd B D" (proof (by congr)))
		(theorem F lzMoreTimes ((C P class)) #"pNat C /\ pNat P -> pMul P (ms C) = pAdd (pMul C P) P" '(mEqTrd (sylc pMulS anr anl) (Lsyl Taddeq1 (Dmulcom anr anl))))
		(theorem F lzTopUnder ((X Q P R T class)) #"(((pNat X /\ pNat Q) /\ (pNat P /\ pNat R)) /\ paLT X P) /\ T = pAdd (pAdd Q P) R -> paLT (pAdd X Q) T" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzPlaceAbove ((X P C B class) (bound d set)) #"((pNat X /\ pNat P) /\ paLT X P) /\ (pNat C /\ paLT C B) -> paLT (pAdd X (pMul C P)) (pMul P B)"
			(let ((nat-x (pth (up 1) 'anl 'anl 'anl)) (nat-p (pth (up 1) 'anl 'anl 'anr)) (nat-c (pth (up 1) 'anr 'anl)) (nat-d `(Lsyl indNatCv ,(fst 'anr))))
				(uses '(d) (pth 'anr 'anr)
					`(Lsyl lzTopUnder (iand (iand (iand (iand ,nat-x ,(times nat-c nat-p)) (iand ,nat-p ,(times nat-d nat-p))) ,(pth (up 1) 'anl 'anr))
						,(tr `(Lsyl Tmuleq2 ,(sym (snd 'anr))) `(Dmuladd ,nat-p (Lsyl pSuccNat ,nat-c) ,nat-d)
							`(Lsyl lzSumOfC (iand (Lsyl lzMoreTimes (iand ,nat-c ,nat-p)) (Dmulcom ,nat-p ,nat-d)))))))))
		(theorem F lzDigitOver ((X P C B class)) #"((pNat X /\ pNat P) /\ paLT X P) /\ (pNat C /\ paLT C B) -> paLT (pAdd X (pMul C P)) (pMul P B)" (named '(!! lzPlaceAbove d)))
		(theorem F lzRestSum ((X H C P Q class)) #"((pNat X /\ pNat H) /\ (pNat C /\ pNat P)) /\ pNat Q -> pAdd (pAdd X (pMul H P)) (pMul C (pMul P Q)) = pAdd X (pMul (pAdd H (pMul C Q)) P)"
			(let* ((nat-x (pth 'anl 'anl 'anl)) (nat-h (pth 'anl 'anl 'anr)) (nat-c (pth 'anl 'anr 'anl)) (nat-p (pth 'anl 'anr 'anr)) (cq (times nat-c 'anr)))
				(tr `(Daddass ,nat-x ,(times nat-h nat-p) ,(times nat-c (times nat-p 'anr)))
					`(Lsyl Taddeq2 ,(sym (tr `(Daddmul ,nat-h ,cq ,nat-p)
						`(Lsyl Taddeq2 ,(tr `(Dmulass ,nat-c anr ,nat-p) `(Lsyl Tmuleq2 (Dmulcom anr ,nat-p))))))))))

		# -- The first digits, and 1 more

		(theorem F lzPairZero ((n x v set)) #"(v = pr n x /\ v = pr mz mz) -> x = mz" (proof (by decide)))
		(theorem F lzAddSet ((A B class) (ha #"xSet A") (hb #"xSet B")) #"xSet (pAdd A B)" 'ldrAddSet)
		(theorem F lzSucSame ((A B class)) #"(pNat A /\ pNat B) /\ ms A = ms B -> A = B" (proof (by lia :cert ((0 1)))))
		(theorem F lzPairParts ((n x k z set)) #"pr n x = pr k z -> n = k /\ x = z" (proof (by decide)))
		(theorem F lzPairPartsC ((N X K Z class) (n x k z set)) #"(n = N /\ x = X) /\ (k = K /\ z = Z) -> ((pr n x = pr k z -> n = k /\ x = z) <-> (pr N X = pr K Z -> N = K /\ X = Z))" (proof (by congr)))
		(theorem F lzPairNatAt ((N X K Z class) (bound n x k z set)) #"((pNat N /\ pNat X) /\ (pNat K /\ pNat Z)) /\ pr N X = pr K Z -> N = K /\ X = Z"
			`(!! opsUse n ,(set-of (pth 'anl 'anl 'anl)) (!! opsUse x ,(set-of (pth (up 1) 'anl 'anl 'anr)) (!! opsUse k ,(set-of (pth (up 2) 'anl 'anr 'anl)) (!! opsUse z ,(set-of (pth (up 3) 'anl 'anr 'anr))
				(Lmpd ,(pth (up 4) 'anr) (mpbid (Lsyl lzPairPartsC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) (La1i lzPairParts))))))))
		(theorem F lzPairNat ((N X K Z class)) #"((pNat N /\ pNat X) /\ (pNat K /\ pNat Z)) /\ pr N X = pr K Z -> N = K /\ X = Z" (named '(!! lzPairNatAt q1 q2 q3 q4)))
		(theorem F lzPairMore ((N X K Z class) (w set)) #"((pNat N /\ pNat X) /\ (pNat K /\ pNat Z)) /\ (w = pr (ms N) X /\ w = pr (ms K) Z) -> N = K /\ X = Z"
			(note `(Lsyl lzPairNat (iand (iand (iand (Lsyl pSuccNat ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr)) (iand (Lsyl pSuccNat ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr))) (mEqTrd ,(sym (pth 'anr 'anl)) ,(pth 'anr 'anr))))
				`(iand (Lsyl lzSucSame (iand (iand ,(pth (up 1) 'anl 'anl 'anl) ,(pth (up 1) 'anl 'anr 'anl)) ,(fst 'anr))) ,(snd 'anr))))
		(theorem F lzDigitsNone ((D class) (bound z n v set)) "lz_digits D mz mz"
			`(ax_mp tru (iand (iand ,(nat 0) ,(nat 0)) (Lsyl (!! lzSomeFold z n v)
				,(put-as 'z (pS (num 0) (num 0)) (put-as 'n (num 0) (put-as 'v (pS (num 0) (num 0))
					`(iand (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)) (mpbird (Lsyl foldZeroEq (Lsyl obl_isEmpty ,(at 3 2))) ,(eqs (to (at 3 3) (at 3 1))))))))))))
		(define next-text "(pAdd X (pMul C (lz_weight N)))")
		(theorem F lzPairC ((A B C D class)) #"A = B /\ C = D -> pr A C = pr B D" (proof (by congr)))
		(theorem F lzNextPairC ((N K X Y C E class)) #"N = K /\ (X = Y /\ C = E) -> pr (ms N) (pAdd X (pMul C (word_pow lz_base N))) = pr (ms K) (pAdd Y (pMul E (word_pow lz_base K)))" (proof (by congr)))
		(theorem F lzStepMake ((D N X C class) (s t set) (bound k x c set))
			(str "((s = pr N X /\\ t = pr (ms N) " next-text ") /\\ (pNat X /\\ lz_digitAt D N C)) -> iterEdge s t (lz_digitStep D)")
			(let ((nat-n (pth 'anr 'anr 'anl 'anl)) (nat-x (pth 'anr 'anl)) (nat-c (pth 'anr 'anr 'anl 'anr 'anl)))
				`(!! opsUse k ,(set-of nat-n) (!! opsUse x ,(set-of `(Lsyl ,nat-x ,(up 1))) (!! opsUse c ,(set-of `(Lsyl ,nat-c ,(up 2)))
					(Lsyl (bi2i lzDigitStepAt) (Lsyl (!! lzStepIsI k x c)
						,(ex '(k x c)
							`(iand
								(iand
									(mEqTrd ,(pth (up 3) 'anl 'anl) (Lsyl lzPairC (iand ,(sym (at 3 1)) ,(sym (at 3 2)))))
									(mEqTrd ,(pth (up 3) 'anl 'anr) (Lsyl lzNextPairC (iand ,(sym (at 3 1)) (iand ,(sym (at 3 2)) ,(sym (at 3 3)))))))
								(iand (mpbird (Lsyl obl_natC ,(at 3 2)) (Lsyl ,nat-x ,(up 3)))
									(mpbird (Lsyl lzDigitAtC (iand ,(at 3 1) ,(at 3 3))) ,(pth (up 3) 'anr 'anr))))))))))))
		(theorem F lzDigitsMore ((D N X C class) (bound z n v m w k x c u set)) (str "lz_digits D N X /\\ lz_digitAt D N C -> lz_digits D (ms N) " next-text)
			(let* ((nat-n (pth 'anl 'anl 'anl)) (nat-x (pth 'anl 'anl 'anr)) (nat-c (pth 'anr 'anl 'anr 'anl)) (more (plus nat-x (times nat-c '(La1i lzWeightNat)))))
				`(iand (iand (Lsyl pSuccNat ,nat-n) ,more)
					,(uses '(z n v) `(Lsyl (!! lzSomeFoldE z n v) ,(pth 'anl 'anr))
						`(!! opsUse m ,(set-of `(Lsyl pSuccNat (Lsyl ,nat-n ,(up 1)))) (!! opsUse w (Lsyl abpD_prSet ,(set-of `(Lsyl ,more ,(up 2))))
							(Lsyl (!! lzSomeFold z m w) ,(ex '(z m w)
								`(iand
									(iand (iand ,(pth (at 3 1) 'anl 'anl 'anl) ,(at 3 2)) ,(at 3 3))
									(Lmpd
										(Lsyl (!! lzStepMake k x c) (iand (iand ,(pth (at 3 1) 'anl 'anr) ,(at 3 3)) (iand (Lsyl ,nat-x ,(up 3)) ,(pth (up 3) 'anr))))
										(Lmpd (Lsyl (!! obl_succOf u) ,(tr (at 3 2) (sym `(Lsyl Tsuceq ,(pth (at 3 1) 'anl 'anl 'anr)))))
											(Lsyl (!! foldSucc n m v w) ,(snd (at 3 1))))))))))))))
		(define last-text #"E. x E. c ((lz_digits D N x /\ lz_digitAt D N c) /\ X = pAdd x (pMul c (lz_weight N)))")
		(def F local lzHasLast ((D N X class) (dummy x c set)) wff last-text)
		(theorem F lzHasLastE ((D N X class) (bound x c set)) (str "lzHasLast D N X -> " last-text) 'Lid)
		(theorem F lzHasLastI ((D N X class) (bound x c set)) (str last-text " -> lzHasLast D N X") 'Lid)
		(theorem F lzDigitsLast ((D N X class) (bound z n v m w k x c u set)) #"pNat N /\ lz_digits D (ms N) X -> lzHasLast D N X"
			(uses '(z m w) `(Lsyl (!! lzSomeFoldE z m w) ,(pth 'anr 'anr))
				`(!! opsUse n ,(set-of (pth 'anl 'anl))
					,(uses '(v)
						`(Lmpd ,(snd 'anlr) (Lsyl (bi1d (!! foldSuccEq n m w v)) (Lsyl (!! obl_succOf u) (mEqTrd ,(pth 'anlr 'anl 'anl 'anr) (Lsyl Tsuceq ,(sym 'anr))))))
						(uses '(k x c) `(Lsyl (!! lzStepIsE k x c) (Lsyl (bi1i lzDigitStepAt) ,(snd 'anr)))
							(let*
								((nat-k (pth 'anr 'anr 'anr 'anl 'anl)) (nat-n (pth (up 4) 'anl)) (nat-x (pth (up 4) 'anr 'anl 'anr))
									(same `(Lsyl lzPairMore (iand (iand (iand ,nat-n ,nat-x) (iand ,nat-k ,(plus (pth 'anr 'anr 'anl) (times (pth 'anr 'anr 'anr 'anl 'anr 'anl) '(La1i lzWeightNat)))))
										(iand ,(snd (fst (at 4 1))) ,(pth 'anr 'anl 'anr))))))
								(note same
									(let ((k-is (sym (fst 'anr))) (it (λ path (apply pth (cons (at 5 4) path)))))
										`(Lsyl (!! lzHasLastI x c) ,(ex '(x c) `(iand
											(iand
												(iand (iand ,(pth (up 5) 'anl) ,(it 'anr 'anl)) (Lsyl (!! lzSomeFold z n v) ,(ex '(z n v)
													`(iand (iand (iand ,(pth (at 5 1) 'anl 'anl 'anl) ,(at 5 2)) (mEqTrd ,(it 'anl 'anl) (Lsyl lzPairC (iand ,k-is ,refl)))) ,(fst (at 5 3))))))
												(mpbid (Lsyl lzDigitAtC (iand ,k-is ,refl)) ,(it 'anr 'anr)))
											,(tr (snd 'anr) `(Lsyl Taddeq2 (Lsyl Tmuleq2 (Lsyl lzWeightC ,k-is)))))))))))))))
		(theorem F lzDigitsNo ((D X class) (bound z n v x set)) #"lz_digits D mz X -> X = mz"
			(uses '(z n v) '(Lsyl (!! lzSomeFoldE z n v) anr)
				`(!! opsUse x ,(set-of (pth 'anl 'anl 'anr))
					,(tr (sym 'anr) `(Lsyl lzPairZero (iand
						,(tr (snd (fst 'anlr)) `(Lsyl lzPairC (iand ,(sym (snd (fst (fst 'anlr)))) ,(sym 'anr))))
						,(tr `(Lsyl (bi2i mSetEq) (mpbid (Lsyl foldZeroEq (Lsyl obl_isEmpty ,(snd (fst (fst 'anlr))))) ,(snd 'anlr))) (fst (fst (fst 'anlr))))))))))
		(theorem F pub lz_digitsNone ((D class)) "lz_digits D mz mz" (named '(!! lzDigitsNone q1 q2 q3)))
		(theorem F pub lz_digitsMore ((D N X C class)) (str "lz_digits D N X /\\ lz_digitAt D N C -> lz_digits D (ms N) " next-text)
			(named '(!! lzDigitsMore d1 d2 d3 d4 d5 d6 d7 d8 d9)))
		(theorem F pub lz_digitsLast ((D N X class) (bound x c set)) #"pNat N /\ lz_digits D (ms N) X -> E. x E. c ((lz_digits D N x /\ lz_digitAt D N c) /\ X = pAdd x (pMul c (lz_weight N)))"
			(named '(Lsyl (!! lzHasLastE x c) (!! lzDigitsLast d1 d2 d3 d4 d5 d6 d7 d8 d9))))
		(theorem F pub lz_digitsZero ((D X class)) #"lz_digits D mz X -> X = mz" (named '(!! lzDigitsNo d1 d2 d3 d4)))

		# -- By induction on their count

		(theorem F lzDigitsC ((D N M X Z class)) #"N = M /\ X = Z -> (lz_digits D N X <-> lz_digits D M Z)" (proof (by congr)))
		(theorem F lzTopC ((Y W C D P class)) #"Y = W /\ C = D -> pAdd Y (pMul C P) = pAdd W (pMul D P)" (proof (by congr)))
		(define last (λ (n path) `(Lsyl (!! lz_digitsLast ,@n) (iand ,(pth (up 1) 'anl) ,path))))
		(define (nat-of digits) (pth digits 'anl 'anr))

		(define F (every F 'lzUnder '(D) '(x) (λ (k x) (str "lz_digits D " k " " x " -> paLT " x " (lz_weight " k ")"))))
		(theorem F lzUnder0 ((D class) (x set)) "lz_digits D mz x -> paLT x (lz_weight mz)"
			`(mpbird (La1i (ax_mp lzWeightNone ordLtCongR)) (mpbird (Lsyl word_ltCongL lz_digitsZero) (La1i (ax_mp pZeroNat ordLtSuccSelf)))))
		(theorem F lzUnderS ((D class) (x k set) (bound y c x1 set)) #"pNat k /\ lzUnderAll D k -> (lz_digits D (ms k) x -> paLT x (lz_weight (ms k)))"
			`(exp ,(uses '(y c) (last '(y c) 'anr)
				(let ((y-in (pth 'anr 'anl 'anl)) (c-in (pth 'anr 'anl 'anr)))
					`(mpbird (Lsyl word_ltCongL ,(snd 'anr)) (mpbird (Lsyl ordLtCongR (Lsyl lzWeightNext ,(pth (up 2) 'anl)))
						(Lsyl lzDigitOver (iand
							(iand (iand ,(nat-of y-in) (La1i lzWeightNat)) (Lmpd ,y-in (Lsyl (!! lzUnderAt x1 ,V) ,(pth (up 2) 'anr))))
							,(pth c-in 'anl 'anr)))))))))
		(define F (induct F 'lzUnder '((D class)) '(D) '(x) '(y c x1) #f 'lzUnder0 '(!! lzUnderS y c x1)))
		(theorem F lzUnderHas ((D K class)) "pNat K -> lzUnderAll D K" (named 'lzUnderOf))
		(theorem F lzDigitsNat ((D N X class) (bound x x1 set)) #"lz_digits D N X -> pNat N /\ (pNat X /\ paLT X (lz_weight N))"
			`(iand (Lsyl anl anl) (iand (Lsyl anr anl) (!! opsUse x ,(set-of '(Lsyl anr anl))
				(mpbid (Lsyl word_ltCongL anr) (Lmpd (mpbird (Lsyl lzDigitsC (iand ,refl anr)) anl) (Lsyl (!! lzUnderAt x1 ,V) (Lsyl lzUnderHas ,(pth 'anl 'anl 'anl)))))))))
		(theorem F pub lz_digitsNat ((D N X class)) #"lz_digits D N X -> pNat N /\ (pNat X /\ paLT X (lz_weight N))" (named '(!! lzDigitsNat q1 q2)))

		(define F (every F 'lzOneValue '(D) '(x z) (λ (k x z) (str "lz_digits D " k " " x " /\\ lz_digits D " k " " z " -> " x " = " z))))
		(theorem F lzOneValue0 ((D class) (x z set)) #"lz_digits D mz x /\ lz_digits D mz z -> x = z" (to '(Lsyl lz_digitsZero anl) '(Lsyl lz_digitsZero anr)))
		(theorem F lzOneValueS ((D class) (x z k set) (bound y c w d x1 z1 set)) #"pNat k /\ lzOneValueAll D k -> (lz_digits D (ms k) x /\ lz_digits D (ms k) z -> x = z)"
			`(exp ,(uses '(y c) (last '(y c) '(Lsyl anl anr))
				(uses '(w d) `(Lsyl (!! lz_digitsLast w d) (iand ,(pth (up 2) 'anl) ,(snd 'anlr)))
					(let ((l (at 2 1)) (r 'anr))
						(tr (snd l) `(Lsyl lzTopC (iand
							(Lmpd (iand ,(pth l 'anl 'anl) ,(pth r 'anl 'anl)) (Lsyl (!! lzOneValueAt x1 z1 ,V ,V) ,(pth (up 3) 'anr)))
							(Lsyl lz_digitOnce (iand ,(pth l 'anl 'anr) ,(pth r 'anl 'anr))))) (sym (snd r))))))))
		(define F (induct F 'lzOneValue '((D class)) '(D) '(x z) '(y c w d x1 z1) #f 'lzOneValue0 '(!! lzOneValueS y c w d x1 z1)))
		(theorem F lzOneValueHas ((D K class)) "pNat K -> lzOneValueAll D K" (named 'lzOneValueOf))
		(theorem F lzDigitsOnce ((D N X Z class) (bound x z x1 z1 set)) #"lz_digits D N X /\ lz_digits D N Z -> X = Z"
			`(!! opsUse x ,(set-of (nat-of 'anl)) (!! opsUse z ,(set-of (nat-of '(Lsyl anr anl)))
				,(tr (sym 'anlr)
					`(Lmpd (iand (mpbird (Lsyl lzDigitsC (iand ,refl anlr)) ,(pth (up 2) 'anl)) (mpbird (Lsyl lzDigitsC (iand ,refl anr)) ,(pth (up 2) 'anr)))
						(Lsyl (!! lzOneValueAt x1 z1 ,V ,V) (Lsyl lzOneValueHas ,(pth (up 2) 'anl 'anl 'anl)))) 'anr))))
		(theorem F pub lz_digitsOnce ((D N X Z class)) #"lz_digits D N X /\ lz_digits D N Z -> X = Z" (named '(!! lzDigitsOnce q1 q2 q3 q4)))

		# digit I is there
		(def F local lzHasDigit ((D I class) (dummy c set)) wff "E. c lz_digitAt D I c")
		(theorem F lzHasDigitE ((D I class) (bound c set)) "lzHasDigit D I -> E. c lz_digitAt D I c" 'Lid)
		(theorem F lzHasDigitI ((D I class) (bound c set)) "E. c lz_digitAt D I c -> lzHasDigit D I" 'Lid)
		(theorem F lzNotLast ((I K class)) #"(pNat I /\ pNat K) /\ (paLT I (ms K) /\ ~ I = K) -> paLT I K"
			`(Lmpd (Lmpd ,(pth 'anr 'anl) (sylc abp_mvLtS ,(pth 'anl 'anl) ,(pth 'anl 'anr))) (eord (exp anr) (exp (sylc absurd (Lsyl ,(pth 'anr 'anr) anl) anr)))))
		(define F (every F 'lzRead '(D I) '(x) (λ (k x) (str "lz_digits D " k " " x " /\\ paLT I " k " -> lzHasDigit D I"))))
		(theorem F lzNoneBefore ((I class) (Q wff)) #"pNat I /\ paLT I mz -> Q" '(sylc absurd (Lsyl lzNoneBelow anl) anr))
		(theorem F lzRead0 ((D I class) (x set)) #"pNat I -> (lz_digits D mz x /\ paLT I mz -> lzHasDigit D I)" '(exp (Lsyl lzNoneBefore (iand anl (Lsyl anr anr)))))
		(theorem F lzReadS ((D I class) (x k set) (bound y c x1 set)) #"(pNat I /\ pNat k) /\ lzReadAll D I k -> (lz_digits D (ms k) x /\ paLT I (ms k) -> lzHasDigit D I)"
			`(exp ,(uses '(y c) `(Lsyl (!! lz_digitsLast y c) (iand ,(pth 'anl 'anl 'anr) (Lsyl anl anr)))
				(split '(La1i em)
					`(Lsyl (!! lzHasDigitI c) ,(ex '(c) `(mpbird (Lsyl lzDigitAtC (iand anr ,refl)) ,(pth 'anlr 'anl 'anr))))
					`(Lmpd (iand ,(pth 'anlr 'anl 'anl) (Lsyl lzNotLast (iand ,(pth (up 3) 'anl) (iand ,(snd (at 3 1)) anr)))) (Lsyl (!! lzReadAt x1 ,V) ,(pth (up 3) 'anr)))))))
		(define F (induct F 'lzRead '((D I class)) '(D I) '(x) '(y c x1) "pNat I" 'lzRead0 '(!! lzReadS y c x1)))
		(theorem F lzReadHas ((D I K class)) "pNat I -> pNat K -> lzReadAll D I K" (named 'lzReadOf))
		(theorem F lzDigitsRead ((D N X I class) (bound c x x1 set)) #"lz_digits D N X /\ (pNat I /\ paLT I N) -> E. c lz_digitAt D I c"
			`(!! opsUse x ,(set-of (nat-of 'anl)) (Lsyl (!! lzHasDigitE c)
				(Lmpd (iand (mpbird (Lsyl lzDigitsC (iand ,refl anr)) ,(pth (up 1) 'anl)) ,(pth (up 1) 'anr 'anr))
					(Lsyl (!! lzReadAt x1 ,V) (Lmpd ,(pth (up 1) 'anl 'anl 'anl) (Lsyl lzReadHas ,(pth (up 1) 'anr 'anl))))))))
		(theorem F pub lz_digitsRead ((D N X I class) (bound c set)) #"lz_digits D N X /\ (pNat I /\ paLT I N) -> E. c lz_digitAt D I c"
			(named '(!! lzDigitsRead c d1 d2)))

		# the first I ones
		(define first-text #"E. y E. h (lz_digits D I y /\ (pNat h /\ X = pAdd y (pMul h (lz_weight I))))")
		(def F local lzHasFirst ((D I X class) (dummy y h set)) wff first-text)
		(theorem F lzHasFirstE ((D I X class) (bound y h set)) (str "lzHasFirst D I X -> " first-text) 'Lid)
		(theorem F lzHasFirstI ((D I X class) (bound y h set)) (str first-text " -> lzHasFirst D I X") 'Lid)
		(theorem F lzHasFirstC ((D I X Z class)) #"X = Z -> (lzHasFirst D I X <-> lzHasFirst D I Z)" (proof (by congr)))
		(theorem F lzLowPartC ((D I X Y Z H K class)) #"Y = Z /\ H = K -> ((lz_digits D I Y /\ (pNat H /\ X = pAdd Y (pMul H (lz_weight I)))) <-> (lz_digits D I Z /\ (pNat K /\ X = pAdd Z (pMul K (lz_weight I)))))" (proof (by congr)))
		(theorem F lzLowPartSome ((D I X Y H class) (bound y h set)) #"lz_digits D I Y /\ (pNat H /\ X = pAdd Y (pMul H (lz_weight I))) -> lzHasFirst D I X"
			`(!! opsUse y ,(set-of (nat-of 'anl)) (!! opsUse h ,(set-of (pth (up 1) 'anr 'anl))
				(Lsyl (!! lzHasFirstI y h) ,(ex '(y h) `(mpbird (Lsyl lzLowPartC (iand anlr anr)) ,(up 2)))))))
		(theorem F lzNoTimes ((X P class)) #"pNat X /\ pNat P -> X = pAdd X (pMul mz P)" (proof (by lia)))
		(theorem F lzLowPartSelf ((D I X class) (bound y h set)) #"lz_digits D I X -> lzHasFirst D I X"
			`(Lsyl (!! lzLowPartSome y h) (iand Lid (iand ,(nat 0) (Lsyl lzNoTimes (iand (Lsyl anr anl) (La1i lzWeightNat)))))))
		(define F (every F 'lzLowPart '(D I) '(x) (λ (k x) (str "lz_digits D " k " " x " /\\ ~ paLT " k " I -> lzHasFirst D I " x))))
		(theorem F lzNoneOver ((I class)) #"pNat I /\ ~ paLT mz I -> mz = I"
			`(Lmpd (sylc word_compare anl ,(nat 0)) (eord
				(exp (Lmpd (bytes_leCases ,(nat 0) anr) (eord (exp anr) (exp (sylc absurd (Lsyl anr ,(up 2)) anr)))))
				(exp (sylc absurd (Lsyl lzNoneBelow (Lsyl anl anl)) anr)))))
		(theorem F lzNextNotOver ((I K class)) #"(pNat I /\ pNat K) /\ paLT I (ms K) -> ~ paLT K I" (proof (by lia :cert ((0 1)))))
		(theorem F lzOverLast ((I K class)) #"(pNat I /\ pNat K) /\ (~ paLT (ms K) I /\ ~ ms K = I) -> ~ paLT K I"
			`(Lmpd (sylc word_compare (Lsyl pSuccNat ,(pth 'anl 'anr)) ,(pth 'anl 'anl)) (eord
				(exp (Lmpd (bytes_leCases (Lsyl ,(pth 'anl 'anl) anl) anr) (eord
					(exp (sylc absurd (Lsyl ,(pth 'anr 'anr) ,(up 2)) (opsSym anr)))
					(exp (Lsyl lzNextNotOver (iand (Lsyl anl ,(up 2)) anr))))))
				(exp (sylc absurd (Lsyl ,(pth 'anr 'anl) anl) anr)))))
		(theorem F lzLowPart0 ((D I class) (x set) (bound y h set)) #"pNat I -> (lz_digits D mz x /\ ~ paLT mz I -> lzHasFirst D I x)"
			`(exp (Lsyl (!! lzLowPartSelf y h) (mpbid (Lsyl lzDigitsC (iand (Lsyl lzNoneOver (iand anl (Lsyl anr anr))) ,refl)) (Lsyl anl anr)))))
		(theorem F lzLowPartS ((D I class) (x k set) (bound y c z h q p r x1 set)) #"(pNat I /\ pNat k) /\ lzLowPartAll D I k -> (lz_digits D (ms k) x /\ ~ paLT (ms k) I -> lzHasFirst D I x)"
			`(exp ,(split '(La1i em)
				`(Lsyl (!! lzLowPartSelf y h) (mpbid (Lsyl lzDigitsC (iand anr ,refl)) ,(pth 'anl 'anr 'anl)))
				(note `(Lsyl lzOverLast (iand ,(pth (up 2) 'anl) (iand ,(snd 'anlr) anr)))
					(uses '(y c) `(Lsyl (!! lz_digitsLast y c) (iand ,(pth (up 3) 'anl 'anr) ,(fst (at 3 1))))
						(uses '(z h) `(Lsyl (!! lzHasFirstE z h) (Lmpd (iand ,(pth 'anr 'anl 'anl) anlr) (Lsyl (!! lzLowPartAt x1 ,V) ,(pth (up 4) 'anr))))
							(uses '(q) `(Lsyl (!! skmGap q) (iand ,(pth (up 5) 'anl) ,(at 5 3)))
								(let* ((nat-q `(Lsyl indNatCv ,(fst 'anr))) (nat-i (pth (up 6) 'anl 'anl)) (nat-c (pth (at 6 4) 'anl 'anr 'anl 'anr 'anl)) (nat-h (pth (at 6 5) 'anr 'anl)) (places '(La1i lzWeightNat))
										(z-in (fst (at 6 5))))
									`(Lsyl (!! lzLowPartSome p r) (iand ,z-in (iand ,(plus nat-h (times nat-c places))
										,(tr (snd (at 6 4))
											`(Lsyl lzSumOfC (iand ,(snd (snd (at 6 5))) (Lsyl Tmuleq2 ,(tr `(Lsyl lzWeightC ,(sym (snd 'anr))) `(Lsyl lzWeightAdd (iand ,nat-i ,nat-q))))))
											`(Lsyl lzRestSum (iand (iand (iand ,(nat-of z-in) ,nat-h) (iand ,nat-c ,places)) ,places))))))))))))))
		(define F (induct F 'lzLowPart '((D I class)) '(D I) '(x) '(y c z h q p r x1) "pNat I" '(!! lzLowPart0 y h) '(!! lzLowPartS y c z h q p r x1)))
		(theorem F lzLowPartHas ((D I K class)) "pNat I -> pNat K -> lzLowPartAll D I K" (named 'lzLowPartOf))
		(theorem F lzDigitsFirst ((D N X I class) (bound y h x x1 set)) (str #"lz_digits D N X /\ (pNat I /\ ~ paLT N I) -> " first-text)
			`(!! opsUse x ,(set-of (nat-of 'anl)) (Lsyl (!! lzHasFirstE y h) (mpbid (Lsyl lzHasFirstC anr)
				(Lmpd (iand (mpbird (Lsyl lzDigitsC (iand ,refl anr)) ,(pth (up 1) 'anl)) ,(pth (up 1) 'anr 'anr))
					(Lsyl (!! lzLowPartAt x1 ,V) (Lmpd ,(pth (up 1) 'anl 'anl 'anl) (Lsyl lzLowPartHas ,(pth (up 1) 'anr 'anl)))))))))
		(theorem F pub lz_digitsFirst ((D N X I class) (bound x h set)) #"lz_digits D N X /\ (pNat I /\ ~ paLT N I) -> E. x E. h (lz_digits D I x /\ (pNat h /\ X = pAdd x (pMul h (lz_weight I))))"
			(named '(!! lzDigitsFirst x h d1 d2)))

		# other octets with the same digits
		(define same-text #"A. j A. d (paLT j N /\ lz_digitAt D j d -> lz_digitAt E j d)")
		(def F lz_digitsSame ((D E N class) (dummy j d set)) wff same-text)
		(theorem F lzSameE ((D E N class) (bound j d set)) (str "lz_digitsSame D E N -> " same-text) 'Lid)
		(theorem F lzSameI ((D E N class) (bound j d set)) (str same-text " -> lz_digitsSame D E N") 'Lid)
		(theorem F lzSameOneC ((D E N J X class) (j d set)) #"j = J /\ d = X -> ((paLT j N /\ lz_digitAt D j d -> lz_digitAt E j d) <-> (paLT J N /\ lz_digitAt D J X -> lz_digitAt E J X))" (proof (by congr)))
		(theorem F lzDigitSameAt ((D E N J X class) (bound j d set)) #"lz_digitsSame D E N /\ (paLT J N /\ lz_digitAt D J X) -> lz_digitAt E J X"
			`(!! opsUse j ,(set-of (pth 'anr 'anr 'anl 'anl)) (!! opsUse d ,(set-of `(Lsyl ,(pth 'anr 'anr 'anl 'anr 'anl) anl))
				(Lmpd ,(pth (up 2) 'anr) (mpbid (Lsyl lzSameOneC (iand anlr anr)) ,(all-of '(j d) `(Lsyl (!! lzSameE j d) (Lsyl anl ,(up 2)))))))))
		(theorem F pub lz_digitSameAt ((D E N J X class)) #"lz_digitsSame D E N /\ (paLT J N /\ lz_digitAt D J X) -> lz_digitAt E J X" (named '(!! lzDigitSameAt j d)))
		(theorem F lzSameLess ((D E class) (k set) (bound j d set)) #"pNat k /\ lz_digitsSame D E (ms k) -> lz_digitsSame D E k"
			`(Lsyl (!! lzSameI j d) (!! iald j (!! iald d (exp
				(Lmpd (iand (Lmpd (Lsyl ordLtSuccSelf ,(fst 'anl)) (Lmpd ,(fst 'anr) (Lsyl ordTrans ,(pth 'anr 'anr 'anl 'anl)))) ,(snd 'anr)) ,(all-of '(j d) `(Lsyl (!! lzSameE j d) ,(snd 'anl)))))))))
		(define F (every F 'lzKeep '(D E) '(x) (λ (k x) (str "lz_digitsSame D E " k " /\\ lz_digits D " k " " x " -> lz_digits E " k " " x))))
		(theorem F lzKeep0 ((D E class) (x set)) #"lz_digitsSame D E mz /\ lz_digits D mz x -> lz_digits E mz x"
			`(mpbird (Lsyl lzDigitsC (iand ,refl (Lsyl lz_digitsZero anr))) (La1i lz_digitsNone)))
		(theorem F lzKeepS ((D E class) (x k set) (bound y c j d x1 set)) #"pNat k /\ lzKeepAll D E k -> (lz_digitsSame D E (ms k) /\ lz_digits D (ms k) x -> lz_digits E (ms k) x)"
			`(exp ,(uses '(y c) (last '(y c) '(Lsyl anr anr))
				(let ((same `(iand ,(pth (up 2) 'anl) ,(fst 'anlr))))
					`(mpbird (Lsyl lzDigitsC (iand ,refl ,(snd 'anr))) (Lsyl lz_digitsMore (iand
						(Lmpd (iand (Lsyl (!! lzSameLess j d) ,same) ,(pth 'anr 'anl 'anl)) (Lsyl (!! lzKeepAt x1 ,V) ,(pth (up 2) 'anr)))
						(Lsyl lz_digitSameAt (iand ,(fst 'anlr) (iand (Lsyl ordLtSuccSelf ,(pth (up 2) 'anl)) ,(pth 'anr 'anl 'anr)))))))))))
		(define F (induct F 'lzKeep '((D E class)) '(D E) '(x) '(y c i d x1) #f 'lzKeep0 '(!! lzKeepS y c i d x1)))
		(theorem F lzKeepHas ((D E K class)) "pNat K -> lzKeepAll D E K" (named 'lzKeepOf))
		(theorem F lzDigitsKeep ((D E N X class) (bound x x1 set)) #"lz_digitsSame D E N /\ lz_digits D N X -> lz_digits E N X"
			`(!! opsUse x ,(set-of (nat-of 'anr)) (mpbid (Lsyl lzDigitsC (iand ,refl anr))
				(Lmpd (iand ,(pth (up 1) 'anl) (mpbird (Lsyl lzDigitsC (iand ,refl anr)) ,(pth (up 1) 'anr)))
					(Lsyl (!! lzKeepAt x1 ,V) (Lsyl lzKeepHas ,(pth (up 1) 'anr 'anl 'anl)))))))
		(theorem F pub lz_digitsKeep ((D E N X class)) #"lz_digitsSame D E N /\ lz_digits D N X -> lz_digits E N X" (named '(!! lzDigitsKeep q1 q2)))
		(theorem F lzBeforeNot ((J I N class)) #"~ paLT I N /\ paLT J N -> ~ J = I" '(Lsyl inot (exp (sylc absurd (Lsyl anl anl) (mpbid (Lsyl word_ltCongL anr) anlr)))))
		(theorem F lzButSame ((D E I N class) (bound j d set)) #"lz_digitsBut D E I /\ (pNat I /\ ~ paLT I N) -> lz_digitsSame D E N"
			`(Lsyl (!! lzSameI j d) (!! iald j (!! iald d (exp (Lsyl lz_digitButAt (iand ,(pth 'anl 'anl) (iand (Lsyl lzBeforeNot (iand ,(pth 'anl 'anr 'anr) ,(fst 'anr))) ,(snd 'anr)))))))))
		(theorem F pub lz_digitsButSame ((D E I N class)) #"lz_digitsBut D E I /\ (pNat I /\ ~ paLT I N) -> lz_digitsSame D E N" (named '(!! lzButSame q1 q2)))

		# a new object
		(define new-text #"((pNat Q /\ pNat N) /\ ~ paLT Q (lz_room N))")
		(define F (every F 'lzZeros '(Q N) '(x) (λ (k x) (str x " = mz /\\ ~ paLT N " k " -> lz_digits (seq_rep mz Q) " k " " x))))
		(theorem F lzZeros0 ((Q N class) (x set)) (str new-text #" -> (x = mz /\ ~ paLT N mz -> lz_digits (seq_rep mz Q) mz x)")
			`(exp (mpbird (Lsyl lzDigitsC (iand ,refl (Lsyl anl anr))) (La1i lz_digitsNone))))
		(theorem F lzZerosIn ((N K class)) #"(pNat N /\ pNat K) /\ ~ paLT N (ms K) -> paLT K N /\ ~ paLT N K" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F lzZerosS ((Q N class) (x k set) (bound x1 set)) (str "(" new-text #" /\ pNat k) /\ lzZerosAll Q N k -> (x = mz /\ ~ paLT N (ms k) -> lz_digits (seq_rep mz Q) (ms k) x)")
			`(exp ,(note `(Lsyl lzZerosIn (iand (iand ,(pth 'anl 'anl 'anl 'anl 'anr) ,(pth 'anl 'anl 'anr)) (Lsyl anr anr)))
				`(mpbird (Lsyl lzDigitsC (iand ,refl ,(tr (fst 'anlr) `(La1i (ax_mp (iani pZeroNat lzWeightNat) lzNoTimes)))))
					(Lsyl lz_digitsMore (iand
						(Lmpd (iand ,refl ,(snd 'anr)) (Lsyl (!! lzZerosAt x1 ,(num 0)) ,(pth (up 2) 'anr)))
						(Lsyl lz_digitNew (iand ,(pth (up 2) 'anl 'anl) (iand ,(pth (up 2) 'anl 'anr) ,(fst 'anr))))))))))
		(define F (induct F 'lzZeros '((Q N class)) '(Q N) '(x) '(x1) new-text 'lzZeros0 '(!! lzZerosS x1)))
		(theorem F lzZerosHas ((Q N K class)) (str new-text " -> pNat K -> lzZerosAll Q N K") (named 'lzZerosOf))
		(theorem F lzDigitsZeros ((Q N class) (bound x1 set)) (str new-text " -> lz_digits (seq_rep mz Q) N mz")
			`(Lmpd (iand ,refl (Lsyl ordIrrefl ,(pth 'anl 'anr))) (Lsyl (!! lzZerosAt x1 ,(num 0)) (Lmpd ,(pth 'anl 'anr) lzZerosHas))))
		(theorem F pub lz_digitsZeros ((Q N class)) (str new-text " -> lz_digits (seq_rep mz Q) N mz") (named '(!! lzDigitsZeros q1)))
))
