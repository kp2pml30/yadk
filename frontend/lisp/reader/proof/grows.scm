# The constants by their slots: 1 more keeps them a row, and the first 10 are those that the runtime reads
(define-library (frontend lisp reader proof grows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp reader proof owns) letters)
		(prefix (only (frontend lisp lower proof names) F) frontend/lisp/lower/proof/names:)
		(prefix (only (frontend lisp reader proof slots) F) frontend/lisp/reader/proof/slots:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/grows"))
		(import-unit F frontend/lisp/lower/proof/names:F)
		(import-unit F frontend/lisp/reader/proof/slots:F)

		(def F lrc_more ((L N X class)) class "lt_add L (pr N X)")
		(theorem F lrcAddAt ((L class) (n x i w set)) #"pr i w e. lrc_more L n x <-> (pr i w e. L \/ i = n /\ w = x)"
			`(ax_mp tru (bitrd (La1i (lnAddAt ,(tset '(i . w)))) (oreqd (La1i biid) (La1i (ibii (xInjD xSetS xSetS xSetS xSetS Lid) (sylc xPairEq anl anr)))))))

		# -- A row from 0 on
		(def F local lrcBelow ((N I class) (dummy k set)) wff #"E. k (paLT k N /\ I = pAdd mz k)")
		(def F local lrcOnlyAt ((L I T W class)) wff "pr I W e. L <-> W = T")
		(def F local lrcOnly ((L I T class) (dummy w set)) wff "A. w lrcOnlyAt L I T w")
		(def F local lrcOne ((L I class) (dummy t set)) wff "E. t lrcOnly L I t")
		(def F local lrcWhere ((L N I W class)) wff "pr I W e. L -> lrcBelow N I")
		(def F local lrcFull ((L N K class)) wff "paLT K N -> lrcOne L (pAdd mz K)")
		(def F local lrcWheres ((L N class) (dummy i w set)) wff "A. i A. w lrcWhere L N i w")
		(def F local lrcFulls ((L N class) (dummy k set)) wff "A. k lrcFull L N k")
		(theorem F lrcRowOf ((L N class)) #"blv_row L mz N -> lrcWheres L N /\ lrcFulls L N" 'Lid)
		(theorem F lrcRowPut ((L N class)) #"lrcWheres L N /\ lrcFulls L N -> blv_row L mz N" 'Lid)
		(theorem F lrcOnlyAtC ((L I T W V class)) "W = V -> (lrcOnlyAt L I T W <-> lrcOnlyAt L I T V)" (proof (by congr)))
		(theorem F lrcOnlyUse ((L I T class) (w set)) "lrcOnly L I T -> lrcOnlyAt L I T w" (use-all '(w1) '(w) 'lrcOnlyAtC))
		(theorem F lrcWhereC ((L N I W J V class)) #"I = J /\ W = V -> (lrcWhere L N I W <-> lrcWhere L N J V)" (proof (by congr)))
		(theorem F lrcWhereUse ((L N class) (i w set)) "lrcWheres L N -> lrcWhere L N i w" (use-all '(i1 w1) '(i w) 'lrcWhereC))
		(theorem F lrcFullC ((L N K J class)) "K = J -> (lrcFull L N K <-> lrcFull L N J)" (proof (by congr)))
		(theorem F lrcFullUse ((L N class) (k set)) "lrcFulls L N -> lrcFull L N k" (use-all '(k1) '(k) 'lrcFullC))
		(theorem F lrcBelowSum ((n k i set)) #"(pNat n /\ pNat k) /\ (paLT k n /\ i = pAdd mz k) -> pNat i /\ paLT i n" (proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F lrcBelowIs ((n i set)) #"pNat n /\ lrcBelow n i -> pNat i /\ paLT i n"
			(open 'anr (list '(k) `(Lsyl lrcBelowSum (iand (iand ,(fst (up 1)) (Lsyl lzUnderNat (iand ,(fst (up 1)) (Lsyl lzUnderNext ,(fst 'anr))))) anr)))))
		(theorem F lrcNotSelf ((n set)) #"pNat n /\ paLT n n -> ~ n = n" (proof (by lia :cert (lt ((0 1))))))
		(theorem F lrcLastBelow ((n k set)) #"pNat n /\ k = n -> paLT k (ms n) /\ n = pAdd mz k" (proof (by lia :cert (((0 1)) ((0 -1))))))
		(theorem F lrcFromZero ((k set)) "pNat k -> pAdd mz k = k" (proof (by lia)))
		(theorem F lrcOneC ((L I J class)) "I = J -> (lrcOne L I <-> lrcOne L J)" (proof (by congr)))
		(theorem F lrcRowMember ((L class) (n i w set)) #"(lrcWheres L n /\ pNat n) /\ pr i w e. L -> pNat i /\ paLT i n"
			`(Lsyl lrcBelowIs (iand ,(snd 'anl) (Lmpd anr (Lsyl lrcWhereUse ,(fst 'anl))))))
		(theorem F lrcRowSlot ((L class) (n k set)) #"lrcFulls L n /\ (pNat k /\ paLT k n) -> lrcOne L k"
			`(mpbid (Lsyl lrcOneC (Lsyl lrcFromZero ,(fst 'anr))) (Lmpd ,(snd 'anr) (Lsyl lrcFullUse anl))))
		(theorem F lrcAddOld ((L class) (n x k set)) #"lrcOne L k /\ ~ k = n -> lrcOne (lrc_more L n x) k"
			(open 'anl (list '(t) (ex '(t) `(!! iald w (bitrd (La1i lrcAddAt) (bitrd
				(ibid (exp ,(cases* 'anr 'anr `(sylc absurd ,(snd (up 3)) ,(fst 'anr)))) (exp (orld anr))) (Lsyl lrcOnlyUse anr))))))))
		(theorem F lrcAddNew ((L class) (n x k set)) #"(lrcWheres L n /\ pNat n) /\ k = n -> lrcOne (lrc_more L n x) k"
			(let ((under `(mpbid (Lsyl lzLessLeft ,(snd (up 3))) ,(snd `(Lsyl lrcRowMember (iand ,(fst (up 3)) anr))))))
				`(!! xPut t1 xSetS (!! iald w (bitrd (La1i lrcAddAt) (ibid
					(exp ,(cases* 'anr
						`(sylc absurd (Lsyl lrcNotSelf (iand ,(snd (fst (up 3))) ,under)) ,refl)
						(tr (snd 'anr) (sym (snd (up 2))))))
					(exp (orrd (iand ,(snd (up 2)) ,(tr 'anr (snd (up 1))))))))))))
		(theorem F lrcRowNext ((L class) (n x set)) #"(lrcWheres L n /\ lrcFulls L n) /\ pNat n -> lrcWheres (lrc_more L n x) (ms n) /\ lrcFulls (lrc_more L n x) (ms n)"
			(let* ((nat-k `(Lsyl lzUnderNat (iand ,(snd 'anl) anr))) (last `(Lsyl lrcLastBelow (iand ,(snd (up 3)) anr))))
				`(iand
					(!! iald i (!! iald w (exp ,(cases* '(Lsyl (bi1i lrcAddAt) anr)
						(note `(Lsyl lrcRowMember (iand (iand ,(fst (fst (up 2))) ,(snd (up 2))) anr))
							`(!! xPut k1 xSetS (iand (mpbird (Lsyl lzLessLeft anr) (Lsyl lzUnderNext ,(snd (snd (up 1)))))
								,(sym `(mEqTrd (Lsyl Taddeq2 anr) (Lsyl lrcFromZero ,(fst (snd (up 1)))))))))
						`(!! xPut k1 xSetS (iand ,(fst last) ,(tr (fst (snd 'anl)) (snd last))))))))
					(!! iald k (exp (mpbird (Lsyl lrcOneC (Lsyl lrcFromZero ,nat-k))
						,(cases* '(La1i em) `(Lsyl lrcAddNew (iand (iand ,(fst (fst (up 2))) ,(snd (up 2))) anr))
							`(Lsyl lrcAddOld (iand (Lsyl lrcRowSlot (iand ,(snd (fst (up 2))) (iand ,(down nat-k)
								(Lsyl lzLastOr (iand (iand ,(snd (up 2)) ,(down nat-k)) (iand ,(down 'anr) anr)))))) anr)))))))))
		(theorem F pub lrc_rowMore ((L class) (n x set)) #"blv_row L mz n /\ pNat n -> blv_row (lrc_more L n x) mz (ms n)"
			'(Lsyl lrcRowPut (Lsyl lrcRowNext (anim1 lrcRowOf))))

		# -- What L has, it has with 1 more
		(theorem F pub lrc_lessMore ((L class) (n x set)) "lrc_less L (lrc_more L n x)"
			'(!! ax_gen s (!! ax_gen y (Lsyl (bi2i lrcAddAt) (orld Lid)))))
		(theorem F pub lrc_moreIn ((L N X class) (hn #"xSet N") (hx #"xSet X")) "pr N X e. lrc_more L N X"
			`(ax_mp tru (Lsyl (bi2i (lnAddAt (xSetP hn hx))) (orrd ,refl))))
		(theorem F pub lrc_lessTrans ((L K M class)) #"lrc_less L K /\ lrc_less K M -> lrc_less L M"
			`(!! iald s (!! iald y (exp (Lmpd (Lmpd anr (Lsyl lrcLessUse ,(fst (up 1)))) (Lsyl lrcLessUse ,(snd (up 1))))))))
		(theorem F lrcLessAll ((L K N X class) (hn #"xSet N") (hx #"xSet X")) #"lrc_less L K /\ pr N X e. L -> pr N X e. K"
			(let ((is `(Lsyl lnInC (iand (sylc xPairEq ,(at 2 1) ,(at 2 2)) ,refl))))
				`(!! opsUse n (La1i hn) (!! opsUse x (La1i hx) (mpbid ,is (Lmpd (mpbird ,is ,(snd (up 2))) (Lsyl lrcLessUse ,(fst (up 2)))))))))

		# -- The first 10 slots
		(define (name s) (cons 10 (letters (string->list s))))
		(define nil '(0 . 0))
		(define (pair-of a b) (cons 2 (cons a b)))
		(define known
			(list (cons 0 (name "Ok")) (cons 1 nil) (cons 3 (pair-of (name "Ok") (pair-of nil nil))) (cons 7 (pair-of (name "Err") (pair-of (name "io") nil)))
				(cons 8 '(7 . 0)) (cons 9 '(1 . 0))))
		(define (each-known p k)
			(define (go i p) (list-ref (map (λ (s) (k s p)) known) i))
			`(iand (iand ,(go 0 (fst (fst p))) ,(go 1 (snd (fst p)))) (iand ,(go 2 (fst (snd p))) (iand ,(go 3 (fst (snd (snd p)))) (iand ,(go 4 (fst (snd (snd (snd p))))) ,(go 5 (snd (snd (snd (snd p))))))))))
		(theorem F pub lrc_slotsLess ((L K class)) #"lrc_less L K /\ lz_slotsOf L -> lz_slotsOf K"
			(each-known 'anr (λ (s p) `(Lsyl (lrcLessAll ,(num-set (car s)) ,(tset (cdr s))) (iand anl ,p)))))
))
