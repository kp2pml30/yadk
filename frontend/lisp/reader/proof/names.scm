# The words of the records for the symbols and numbers of the text: each is that of its datum in the dialect
(define-library (frontend lisp reader proof names)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push letters) number)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(only (frontend lisp reader proof owns) letters turned)
		(prefix (only (frontend lisp reader proof owns) F) frontend/lisp/reader/proof/owns:)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/names"))
		(import-unit F frontend/lisp/reader/proof/owns:F)
		(import-unit F frontend/lisp/lower/proof/linked:F)
		(define nil-set (tset '(0 . 0)))

		# -- A list turned round is 1 list, and turned round again the first one
		(def F local lrcBackAt ((A D T X class)) wff #"(lrn_onto D A X -> lrn_onto T lm_nil X) /\ (lrn_onto A D X -> X = T)")
		(def F local lrcBack ((A D T class) (dummy x set)) wff "A. x lrcBackAt A D T x")
		(theorem F lrcBackAtC ((A D T X B E U Z class)) #"A = B /\ (D = E /\ (T = U /\ X = Z)) -> (lrcBackAt A D T X <-> lrcBackAt B E U Z)" (proof (by congr)))
		(theorem F lrcBackC ((A D T B E U class)) #"A = B /\ (D = E /\ T = U) -> (lrcBack A D T <-> lrcBack B E U)" (proof (by congr)))
		(theorem F lrcBackUse ((A D T class) (x set)) "lrcBack A D T -> lrcBackAt A D T x"
			(use-all '(x1) '(x) `(Lsyl lrcBackAtC (iand ,refl (iand ,refl (iand ,refl Lid))))))
		(theorem F lrcBackNil ((d set)) "lrcBack lm_nil d d" `(!! ax_gen x (iani Lid lrnOntoNilIs)))
		(theorem F lrcBackMore ((x a d t set)) "lrcBack a (lm_pair x d) t -> lrcBack (lm_pair x a) d t"
			`(!! iald z (iand (exp (Lmpd (Lsyl lrn_ontoMore anr) (Lsyl anl (Lsyl lrcBackUse anl)))) (exp (Lmpd (Lsyl lrnOntoMoreIs anr) (Lsyl anr (Lsyl lrcBackUse anl)))))))
		(define onto-tuple (λ (vs) (str "pr " (car vs) " (pr " (cadr vs) " " (caddr vs) ")")))
		(define backs (λ (vs) (str "lrcBack " (car vs) " " (cadr vs) " " (caddr vs))))
		(define F (with-class F "lrcBacks" '() '(a d t) onto-tuple '(a d . t) backs))
		(theorem F lrcBacksNext ((a x d t set)) "pr a (pr (lm_pair x d) t) e. lrcBacksAll -> lrcBack a (lm_pair x d) t"
			`(!! opsUse k (La1i ,(tset '(2 x . d))) (mpbid (Lsyl lrcBackC (iand ,refl (iand anr ,refl)))
				(Lsyl lrcBacksUse (mpbird (Lsyl lnInC (iand (sylc xPairEq ,refl (sylc xPairEq anr ,refl)) ,refl)) anl)))))
		(theorem F lrcBacksStep((i y a d t set) (bound z set)) #"(A. z (z es. i -> z ec. lrcBacksAll) /\ lrnOnto i y) /\ y = pr a (pr d t) -> lrcBack a d t"
			'(:steps (by decide lrcBack lrcBacksAll (through lrcBacksNext lrcBackMore) (back lrcBackNil) (same lrcBackC))))
		(define F (in-class F "lrcBacks" '() '(a d t) onto-tuple backs "lrn_ontoRule" 'lrnOntoAt))
		(theorem F lrcOntoOne ((a d t u set)) #"lrn_onto a d t /\ lrn_onto a d u -> u = t" '(Lmpd anr (Lsyl anr (Lsyl lrcBackUse (Lsyl lrcBacksEach anl)))))
		(define (at-nil p) `(mpbird (Lsyl lrnOntoC (iand ,refl (iand anr ,refl))) ,p))
		(theorem F pub lrc_turnedOne ((a t u set)) #"lrn_onto a lm_nil t /\ lrn_onto a lm_nil u -> u = t"
			`(!! opsUse d (La1i ,nil-set) (Lsyl lrcOntoOne (iand ,(at-nil (fst (up 1))) ,(at-nil (snd (up 1)))))))
		(theorem F pub lrc_turnedBack ((a t set)) #"lrn_onto a lm_nil t -> lrn_onto t lm_nil a"
			`(!! opsUse d (La1i ,nil-set) (Lmpd (mpbird (Lsyl lrnOntoC (iand anr (iand ,refl ,refl))) (La1i lrn_ontoNil)) (Lsyl anl (Lsyl lrcBackUse (Lsyl lrcBacksEach ,(at-nil (up 1))))))))

		# -- The numbers of the symbols, from those of the words of the tree
		(def F lrc_called ((Y M K class) (dummy w l set)) wff
			#"E. w E. l ((pr w K e. Y /\ lrn_spells mz w l) /\ ((~ l = lrn_true /\ ~ l = lrn_false) /\ lrn_onto l lm_nil M))")
		(def F lrc_names ((Y class) (dummy z m k set)) class #"{z | E. m E. k (z = pr m k /\ lrc_called Y m k)}")
		(def F local lrcNamesAll ((Y Z class) (dummy m k set)) wff #"E. m E. k (Z = pr m k /\ lrc_called Y m k)")
		(theorem F lrcNamesC ((Y Z X class)) "Z = X -> (lrcNamesAll Y Z <-> lrcNamesAll Y X)" (proof (by congr)))
		(theorem F lrcCalledC ((Y M K N J class)) #"M = N /\ K = J -> (lrc_called Y M K <-> lrc_called Y N J)" (proof (by congr)))
		(theorem F lrcNamesAt ((Y class) (z set)) "z ec. lrc_names Y <-> lrcNamesAll Y z"
			(with-dummies (d1 d2) '(!! mBeta y1 (Lsyl lrcNamesC (bi2i mSetEq)))))
		(theorem F pub lrc_namesIn ((Y class) (m k set)) "lrc_called Y m k -> pr m k e. lrc_names Y"
			`(!! opsUse z (La1i ,(tset '(m . k))) (mpbid (Lsyl lnInC (iand anr ,refl)) (Lsyl sx_elOf (Lsyl (bi2i lrcNamesAt)
				(!! xPut m1 xSetS (!! xPut k1 xSetS (iand ,(tr (at 3 1) (sym `(sylc xPairEq ,(at 3 2) ,(at 3 3)))) (mpbird (Lsyl lrcCalledC (iand ,(at 3 2) ,(at 3 3))) ,(up 3))))))))))
		(theorem F pub lrc_namesOf ((Y class) (m k set)) "pr m k e. lrc_names Y -> lrc_called Y m k"
			`(!! opsUse z (La1i ,(tset '(m . k))) ,(open '(Lsyl (bi1i lrcNamesAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr (La1i mEqId))) anl))) (list '(n j)
				(let ((is `(Lsyl (xInjD xSetS xSetS xSetS xSetS Lid) ,(tr (sym (snd (up 1))) (fst 'anr)))))
					`(mpbird (Lsyl lrcCalledC ,is) ,(snd 'anr)))))))
		(theorem F lrcNumberIn ((Y W N M class)) "N = M -> (pr W N e. Y <-> pr W M e. Y)" (proof (by congr)))
		(theorem F lrcWordIn ((Y V W N class)) "V = W -> (pr V N e. Y <-> pr W N e. Y)" (proof (by congr)))
		(theorem F lrcOneNumber ((Y class) (m k j set)) #"(lrt_once Y /\ lrt_sole Y) /\ (lrc_called Y m k /\ lrc_called Y m j) -> k = j"
			(open (fst 'anr) (list '(w l) (open (snd (snd (up 1))) (list '(v o)
				(let* ((one (snd (up 1))) (two 'anr) (o-l `(Lsyl lrc_turnedOne (iand (Lsyl lrc_turnedBack ,(snd (snd one))) (Lsyl lrc_turnedBack ,(snd (snd two))))))
						(v-w `(Lsyl lrn_spellsApart (iand ,(snd (fst one)) (mpbid (Lsyl lrnSpellsC (iand ,refl ,o-l)) ,(snd (fst two)))))))
					`(Lsyl lrtOnce (iand ,(fst (fst (up 2))) (iand (iand ,(fst (fst one)) (mpbid (Lsyl lrcWordIn ,v-w) ,(fst (fst two)))) (La1i xSetS))))))))))
		(theorem F lrcOneName ((Y class) (m n k set)) #"(lrt_once Y /\ lrt_sole Y) /\ (lrc_called Y m k /\ lrc_called Y n k) -> m = n"
			(open (fst 'anr) (list '(w l) (open (snd (snd (up 1))) (list '(v o)
				(let* ((one (snd (up 1))) (two 'anr) (w-v `(Lsyl lrtSole (iand ,(snd (fst (up 2))) (iand ,(fst (fst one)) ,(fst (fst two))))))
						(l-o `(Lsyl lrn_spellsSame (iand ,(snd (fst two)) (mpbid (Lsyl lrnSpellsC (iand ,w-v ,refl)) ,(snd (fst one)))))))
					`(Lsyl lrc_turnedOne (iand ,(snd (snd two)) (mpbid (Lsyl lrnOntoC (iand ,l-o (iand ,refl ,refl))) ,(snd (snd one)))))))))))
		(theorem F lrcOnesOf ((Y class)) #"lrt_once Y /\ lrt_sole Y -> lz_oneName (lrc_names Y) /\ lz_oneNumber (lrc_names Y)"
			(let ((each '(iand (Lsyl lrc_namesOf (Lsyl anl anr)) (Lsyl lrc_namesOf (Lsyl anr anr)))))
				`(iand (!! iald m (!! iald n (!! iald k (exp (Lsyl lrcOneName (iand anl ,each))))))
					(!! iald m (!! iald n (!! iald k (exp (Lsyl lrcOneNumber (iand anl ,each)))))))))

		# -- The names that the runtime knows
		(def F lrc_knows ((Y class)) wff
			(flat #"(((lrn_own Y mz (lp_c2 lt_c8 sxt_f (lp_c2 sxt_t sxt_u lm_nil)) /\ lrn_own Y u1 (lp_c2 sxt_e lt_r (lp_c2 sxt_u lt_p lm_nil))) /\
					(lrn_own Y u2 (lp_c2 lt_d sxt_n (lp_c2 sxt_i lt_b lm_nil)) /\ lrn_own Y (Tb1 u1) (lp_c2 lt_p sxt_o lm_nil))) /\
				((lrn_own Y u4 (lp_c3 sxt_e sxt_t sxt_i (lp_c2 lt_r lt_w lm_nil)) /\ lrn_own Y (Tb1 u2) (lp_c2 lt_d sxt_a (lp_c2 sxt_e lt_r lm_nil))) /\
					lrn_own Y (Tb0 (Tb1 u1)) (lp_c2 lt_l sxt_i (lp_c2 sxt_a sxt_f lm_nil)))) /\
				((lrn_own Y (Tb1 (Tb1 u1)) (lp_c2 lt_k lt_cO lm_nil) /\ lrn_own Y u8 (lp_c3 lt_r lt_r lt_cE lm_nil)) /\ lrn_own Y (Tb1 u4) (lp_c2 sxt_o sxt_i lm_nil))"))
		(theorem F pub lrc_knowsGrow ((Y Z class)) #"lrn_less Y Z /\ lrc_knows Y -> lrc_knows Z"
			(let each ((t '((((1 . 1) . (1 . 1)) . ((1 . 1) . 1)) . ((1 . 1) . 1))) (p 'anr))
				(if (pair? t) `(iand ,(each (car t) (fst p)) ,(each (cdr t) (snd p))) `(Lsyl lrn_ownGrows (iand anl ,p)))))
		(theorem F lrcPlainC ((L K M class)) #"L = K -> ((~ L = lrn_true /\ ~ L = lrn_false) /\ lrn_onto L lm_nil M <-> (~ K = lrn_true /\ ~ K = lrn_false) /\ lrn_onto K lm_nil M)" (proof (by congr)))
		(theorem F lrcCalledBy ((Y N L M class) (hl #"xSet L") (hp #"~ L = lrn_true /\ ~ L = lrn_false") (ht #"lrn_onto L lm_nil M")) "lrn_own Y N L -> lrc_called Y M N"
			(open 'Lid (list '(w) (ex '(w) `(!! xPut l1 hl (iand (iand ,(fst (down 'anr)) (mpbird (Lsyl lrnSpellsC (iand ,refl anr)) ,(snd (down 'anr))))
				(mpbird (Lsyl lrcPlainC anr) (La1i (iani hp ht)))))))))
		(theorem F lrcNamedBy ((Y N L M class) (hn #"xSet N") (hm #"xSet M") (hl #"xSet L") (hp #"~ L = lrn_true /\ ~ L = lrn_false") (ht #"lrn_onto L lm_nil M"))
			"lrn_own Y N L -> lz_isNamed (lrc_names Y) (lp_sym M) N"
			`(!! xPut m1 hm (iand (sylc xPairEq ,refl ,(sym 'anr)) (!! opsUse k1 (La1i hn) (mpbid (Lsyl lnInC (iand (sylc xPairEq ,refl anr) ,refl)) (Lsyl lrc_namesIn
				(mpbird (Lsyl lrcCalledC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (lrcCalledBy hl hp ht) ,(up 2)))))))))
		(define (backwards s) (reverse (string->list s)))
		(define (text cs) (foldr (λ (c l) (str "(lp_c " (number c) " " l ")")) "lm_nil" cs))
		(define names '("utf8" "pure" "bind" "op" "write" "read" "fail" "Ok" "Err" "io"))
		(define (plain k) (string->symbol (str "lrcPlain" k)))
		(define F
			(fold
				(λ (u k)
					(let ((l (text (backwards (list-ref names k)))))
						(add-theorem u (plain k) '() (str "~ " l #" = lrn_true /\ ~ " l " = lrn_false") '(:steps (by ground)))))
				F (iota 0 1 (length names))))
		# from that the word K has its number, by RULE
		(define (named rule k p)
			(let ((w (list-ref names k)))
				`(Lsyl (,@rule ,(tset (letters (backwards w))) ,(plain k) ,(turned (backwards w) '())) ,p)))
		(theorem F pub lrc_namesKnown ((Y class)) #"(lrt_once Y /\ lrt_sole Y) /\ lrc_knows Y -> lz_namesOf (lrc_names Y)"
			(let* ((h (fst 'anr)) (a (fst h)) (b (snd h))
					(is (λ (k p) (named (list 'lrcNamedBy (num-set k) (tset (letters (string->list (list-ref names k))))) k p))))
				`(iand (Lsyl lrcOnesOf anl) (iand (iand ,(is 0 (fst (fst a))) ,(is 1 (snd (fst a))))
					(iand (iand ,(is 2 (fst (snd a))) ,(is 3 (snd (snd a)))) (iand ,(is 4 (fst (fst b))) (iand ,(is 5 (snd (fst b))) ,(is 6 (snd b)))))))))
))
