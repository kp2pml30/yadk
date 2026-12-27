# What is known at the start of a block of rank 1: of the names that `known` finds only which of its arguments are objects, and of all else what was known before
(define-library (backend baseline proof starts)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof items) wits)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof tells) F) backend/baseline/proof/tells:)
		(prefix (only (backend baseline proof grows) F) backend/baseline/proof/grows:))
	(export F counts)
	(begin
		(define F (unit "backend/baseline/proof/starts"))
		(import-unit F backend/baseline/proof/tells:F)
		(import-unit F backend/baseline/proof/grows:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (in k . steps) (apply pth (cons (up k) steps)))
		(define same '(La1i mEqId))
		(define iff-same '(La1i Lbiid))
		(define (n k) `(La1i ,(bkM-nat k)))

		# --Which names are arguments that are objects: the name after the J-th word, where that is `any-type`, for the first I words of X
		(define (arg i p j) (str "(pNat " j #" /\ paLT " j " " i #") /\ (" p " = pAdd u1 " j #" /\ pr " j " blc_any_type e. X)"))
		(def F blr_isArg ((I X P class) (dummy j set)) wff (str "E. j (" (arg "I" "P" "j") ")"))
		(theorem F blr_isArgOut ((I X P class) (bound j set)) (str "blr_isArg I X P -> E. j (" (arg "I" "P" "j") ")") 'Lid)
		(theorem F blr_isArgSet ((I X P class) (bound j set)) (str (arg "I" "P" "j") " -> blr_isArg I X P") (named (ex '(j) 'Lid)))
		(theorem F blr_isArgC ((I X P J class) (j set)) (str "j = J -> ((" (arg "I" "P" "j") " -> blr_isArg I X P) <-> (" (arg "I" "P" "J") " -> blr_isArg I X P))") (proof (by congr)))
		(theorem F blr_isArgOf ((I X P J class) (bound j set) (hJ "xSet J")) (str (arg "I" "P" "J") " -> blr_isArg I X P")
			`(ax_mp tru ,(wits '((j hJ)) `(mpbid (Lsyl blr_isArgC ,(at 1 1)) (La1i (!! blr_isArgSet j))))))
		(theorem F blr_oneMore ((I class)) "pNat I -> paLT I (pAdd u1 I)" (proof (by lia)))
		(theorem F blr_lessMore ((J I class)) #"(pNat J /\ pNat I) /\ paLT J I -> paLT J (pAdd u1 I)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_lastEqual ((J I class)) #"(pNat J /\ pNat I) /\ ms J = pAdd u1 I -> J = I" (proof (by lia :cert ((0 1)))))
		(theorem F blr_lastUnder ((J I class)) #"(pNat J /\ pNat I) /\ paLT (ms J) (pAdd u1 I) -> paLT J I" (proof (by lia :cert ((0 1)))))
		(theorem F blr_lastIs ((J I class)) #"((pNat J /\ pNat I) /\ paLT J (pAdd u1 I)) /\ ~ paLT J I -> J = I"
			`(Lmpd (sylc ordSuccBound ,(on 'anl 'anl 'anl) anlr) (eord (exp (Lsyl blr_lastEqual (iand ,(on 'anl 'anl 'anl) anr)))
				(exp (sylc absurd anlr (Lsyl blr_lastUnder (iand ,(on 'anl 'anl 'anl) anr)))))))
		(theorem F blr_argLast ((X class) (i x set)) #"(pNat i /\ pr i blc_any_type e. X) /\ x = pAdd u1 i -> blr_isArg (pAdd u1 i) X x"
			(named `(Lsyl (blr_isArgOf xSetS) (iand (iand anll (Lsyl blr_oneMore anll)) (iand anr anlr)))))
		(theorem F blr_argMore ((X P class) (i set)) #"pNat i /\ blr_isArg i X P -> blr_isArg (pAdd u1 i) X P"
			(named `(Lmpd (Lsyl (!! blr_isArgOut j) anr) (!! opsElim j (exp (Lsyl (!! blr_isArgSet j) (iand
				(iand ,(on 'anr 'anl 'anl) (Lsyl blr_lessMore (iand (iand ,(on 'anr 'anl 'anl) ,(on 'anl 'anl)) ,(on 'anr 'anl 'anr)))) anrr)))))))
		(theorem F blr_argLess ((X P class) (i set)) #"pNat i /\ blr_isArg (pAdd u1 i) X P -> blr_isArg i X P \/ (P = pAdd u1 i /\ pr i blc_any_type e. X)"
			(named `(Lmpd (Lsyl (!! blr_isArgOut j) anr) (!! opsElim j (exp (Lmpd (La1i em) (eord
				(exp (orld (Lsyl (!! blr_isArgSet j) (iand (iand ,(on 'anl 'anr 'anl 'anl) anr) ,(on 'anl 'anr 'anr)))))
				(exp (orrd ,(let ((is `(Lsyl blr_lastIs (iand (iand (iand ,(on 'anl 'anr 'anl 'anl) ,(on 'anl 'anl 'anl)) ,(on 'anl 'anr 'anl 'anr)) anr))))
					`(iand (mEqTrd ,(on 'anl 'anr 'anr 'anl) (Lsyl Taddeq2 ,is)) (Lmpd ,(on 'anl 'anr 'anr 'anr) (Lsyl xElL (Lsyl xEq1 ,is))))))))))))))
		(theorem F blr_argNo ((X P class) (bound j set)) "blr_isArg mz X P -> ~ blr_isArg mz X P"
			`(Lmpd (!! blr_isArgOut j) (!! opsElim j (exp (sylc absurd (Lsyl blr_notBelow ,(on 'anr 'anl 'anl)) ,(on 'anr 'anl 'anr))))))
		(theorem F blr_argNone ((X P class)) "~ blr_isArg mz X P" (named '(ax_mp blr_argNo inot)))

		# --What is known then, for the first I words
		(define (row x z) (str "(blr_isKnown " x #" /\ ((blr_isArg I X " x #" /\ " z #" = pr u1 mz) \/ (~ blr_isArg I X " x #" /\ " z #" = pr mz mz))) \/ (~ blr_isKnown " x #" /\ pr " x " " z " e. Y)"))
		(def F blr_args ((I X Y class) (dummy x z set)) class (str "relationClass x z (" (row "x" "z") ")"))
		(theorem F blr_argsC ((I X Y class) (x z v w set)) (str #"x = v /\ z = w -> (" (row "x" "z") " <-> " (row "v" "w") ")") (proof (by congr)))
		(theorem F blr_argsAt ((I X Y class) (x z set)) (str "pr x z e. blr_args I X Y <-> " (row "x" "z"))
			(named `(bitr3 xEdge (!! relationAt x1 y1 @ exp @ Lsyl blr_argsC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(define (args-is x z) (str "(pr " x " " z " e. blr_args I X Y <-> " (row x z) ")"))
		(theorem F blr_argsD ((I X Y P Z class) (x z set)) (str #"x = P /\ z = Z -> (" (args-is "x" "z") " <-> " (args-is "P" "Z") ")") (proof (by congr)))
		(theorem F blr_argsIs ((I X Y P Z class) (bound x z set) (hP "xSet P") (hZ "xSet Z")) (args-is "P" "Z")
			`(ax_mp tru ,(wits '((x hP) (z hZ)) `(mpbid (Lsyl blr_argsD (iand ,(at 2 1) ,(at 2 2))) (La1i blr_argsAt)))))
		(theorem F blr_argsMove ((I K X Z Y class) (x z set)) "(blr_isArg I X x <-> blr_isArg K Z x) -> (pr x z e. blr_args I X Y <-> pr x z e. blr_args K Z Y)"
			`(bitrd (La1i blr_argsAt) (bitr4d (oreqd (aneqd ,iff-same (oreqd (aneqd Lid ,iff-same) (aneqd (noteqd Lid) ,iff-same))) ,iff-same) (La1i blr_argsAt))))
		# at the start no word is looked at yet, so it doesn't matter which they are
		(theorem F blr_argsFirst ((X Y class) (bound a b c d x z set)) "T. -> blr_args mz X Y = blr_args mz mz Y"
			`(Lsyl (!! obl_relEq a b c d) (!! iald x (!! iald z (Lsyl blr_argsMove (ibid (exp (sylc absurd (La1i blr_argNone) anr)) (exp (sylc absurd (La1i blr_argNone) anr))))))))
		(theorem F blr_argsSame ((X Y class) (i set) (bound a b c d x z set)) #"pNat i /\ ~ pr i blc_any_type e. X -> blr_args (pAdd u1 i) X Y = blr_args i X Y"
			`(Lsyl (!! obl_relEq a b c d) (!! iald x (!! iald z (Lsyl blr_argsMove (ibid
				(exp (Lmpd (Lsyl blr_argLess (iand anll anr)) (eord (exp anr) (exp (sylc absurd ,(on 'anl 'anl 'anr) (Lsyl anr anr))))))
				(exp (Lsyl blr_argMore (iand anll anr)))))))))
		(theorem F blr_argsStep ((X Y class) (i set) (bound a b c d x z set))
			#"(pNat i /\ blr_isKnown (pAdd u1 i)) /\ pr i blc_any_type e. X -> blr_args (pAdd u1 i) X Y = yb_set (blr_args i X Y) (pAdd u1 i) (pr u1 mz)"
			(let* ((nat-i (λ (k) (in k 'anl 'anl))) (is-arg (λ (k p) `(Lsyl blr_argLast (iand (iand ,(nat-i k) ,(in k 'anr)) ,p)))) (known (λ (k p) `(mpbird ,(congr 'congr_blr_isKnown p) ,(in k 'anl 'anr))))
					(other (λ (k p) `(Lsyl blr_argsMove (ibid
						(exp (Lmpd (Lsyl blr_argLess (iand ,(nat-i (+ k 1)) anr)) (eord (exp anr) (exp (sylc absurd (Lsyl ,p ,(up 2)) (Lsyl anl anr))))))
						(exp (Lsyl blr_argMore (iand ,(nat-i (+ k 1)) anr))))))))
				`(Lsyl (!! obl_relEq a b c d) (!! iald x (!! iald z (ibid
					(exp (Lsyl (!! blr_putIn a b xSetS xSetS)(Lmpd (La1i em) (eord
						(exp (orld (iand anr (Lmpd (Lsyl (bi1i blr_argsAt) anlr) (eord
							(exp (Lmpd anrr (eord (exp anrr) (exp (sylc absurd (Lsyl anl anr) ,(is-arg 4 (on 'anl 'anl 'anr)))))))
							(exp (sylc absurd (Lsyl anl anr) ,(known 3 'anlr))))))))
						(exp (orrd (iand anr (mpbid ,(other 2 'anr) anlr))))))))
					(exp (Lmpd (Lsyl blr_putOut anr) (eord
						(exp (Lsyl (bi2i blr_argsAt) (orld (iand ,(known 2 'anrl) (orld (iand ,(is-arg 2 'anrl) anrr))))))
						(exp (mpbird ,(other 2 'anrl) anrr)))))))))))
		# they are a set if Y is one: the names are numbers, and what is known of them is 1 of 2 pairs
		(theorem F blr_unAt ((q U w p set) (bound y z set)) #"A. y (E. z (y es. z /\ z es. q) -> y es. U) -> w es. p -> p es. q -> w es. U"
			'(!! get y @ exp @ exp @ exp @ sylc memberFlip (Lsyl eqcom an3l) @ Lmpd
				(Lsyl (!! put z @ exp @ iand (sylc memberFrom anl anrl) (sylc memberFlip anl anrr)) (iand (sylc memberFlip an3l anlr) anr)) anllr))
		(theorem F blr_inSet ((a b t y set) (Y class) (bound x set)) #"(t = pr a b /\ y = Y) /\ pr a b e. Y -> t es. y"
			'(Lsyl (bi1i mMember) (Lsyl (!! eex x @ mpbid (Lsyl xClel @ Lsyl (bi1i mSetEq) anl) anr) (Lsyl (bi1i (!! df_clel x)) (sylc xElL (opsSym anll) (sylc xElR (opsSym anlr) anr))))))
		(theorem F blr_argsAreSet ((I X Y class) (bound y o c d e1 e2 p q u U s t w z a b i x set) (hY "xSet Y")) "xSet (blr_args I X Y)"
			(let* ((h (λ (k i) `(Lsyl ,(at 10 i) ,(up k)))) (t-is (λ (k) `(Lsyl (bi1i xOp) ,(in k 'anr 'anl)))) (up-to (λ (k side p) `(Lmpd (Lsyl ,side ,(h k 9)) (Lmpd ,p (Lsyl (!! blr_unAt w z) ,(h k 10))))))
					(one (λ (k lemma i b-is) `(,lemma (Lsyl (bi1i mSetEq) (mEqTrd ,b-is (opsSym ,(h k i)))))))
					(finite `(mpbird (Lsyl (! insertAt e1 d e2 i) ,(h 4 6)) (orld (mpbird (Lsyl (! insertAt o c e1 i) ,(h 4 5)) (orld (mpbird (Lsyl (!! omegaFinite i) ,(h 4 2)) anrl))))))
					(pair `(mpbird (Lsyl (! insertAt e1 d e2 b) ,(h 4 6)) (Lmpd ,(on 'anl 'anr 'anr) (eord
						(exp (orld (mpbird (Lsyl (! insertAt o c e1 b) ,(h 5 5)) ,(one 5 'orrd 3 'anrr))))
						(exp ,(one 5 'orrd 4 'anrr))))))
					(known `(!! opsUseNat i ,(on 'anr 'anl 'anl)
						,(up-to 4 'upLeft `(Lmpd (Lsyl (bi2i xOp) (mEqTrd ,(t-is 2) (sylc xPairEq (opsSym anrr) ,same))) (bsOp ,(h 4 7) ,(h 4 8) ,finite ,pair)))))
					(other (up-to 3 'upRight `(Lsyl (!! blr_inSet x) (iand (iand ,(t-is 1) ,(h 3 1)) anrr)))))
				`(ax_mp tru ,(wits
					`((y hY) (o (!! omegaExists o)) (c ,(pS (num 1) (num 0))) (d ,(pS (num 0) (num 0))) (e1 (! insertExists o c e1)) (e2 (! insertExists e1 d e2)) (p (! powerBound e2 p))
						(q (! powerBound p q)) (u (! pairExists q y u)) (U (! ax_un U w z u)))
					`(Lsyl (!! bsSep s t) (!! iald t (exp (Lmpd (Lsyl (bi1i (!! relationBit a b)) anr) (!! opsElim a (!! opsElim b (exp (Lmpd anrr (eord (exp ,known) (exp ,other))))))))))))))
		(theorem F pub blr_argsSet ((I X Y class) (hY "xSet Y")) "xSet (blr_args I X Y)" (named '(blr_argsAreSet hY)))
		# behind the names all is as it was
		(theorem F blr_notNamesOwn () "blr_isKnown blc_names -> ~ blr_isKnown blc_names" `(sylc absurd blr_notNames ,same))
		(theorem F blr_namesUnknown () "~ blr_isKnown blc_names" '(ax_mp blr_notNamesOwn inot))
		(define end-set (num (offset "blc_names")))
		(theorem F pub blr_argsKeep ((I X Y C class) (hC "xSet C")) "pr blc_names C e. Y -> pr blc_names C e. blr_args I X Y"
			(named `(Lsyl (bi2i (blr_argsIs ,end-set hC)) (orrd (iand (La1i blr_namesUnknown) Lid)))))
		(theorem F blr_argsKept ((I X Y C class) (hC "xSet C")) "pr blc_names C e. blr_args I X Y -> pr blc_names C e. Y"
			(named `(Lmpd (bi1i (blr_argsIs ,end-set hC)) (eord (exp (sylc absurd (La1i blr_namesUnknown) anrl)) (exp anrr)))))

		# --`a-new-number` writes 2 words of the struct
		(define counts '(("last-block" "gen") ("scope" "wide")))
		(def F blr_counts ((A class)) class (region-text counts))
		(define order "bls_order A B C O S")
		(define (word m f x) (str "mem_raw_loadRel " m " (pAdd A blf_" f ") u8 " x))
		(define change #"(bls_order A B C O S /\ blm_same (blr_counts A) M N)")
		(define known-span '(("known" "arena")))
		(theorem F blr_knownFar ((A B C O S Sx M N class) (bound x w v set))
			(str "(" order #" /\ (blm_far Sx " (region-text known-span) #" /\ blm_same Sx M N)) -> blr_knownStays M N A")
			(let* ((order (in 1 'anl)) (a `(Lsyl bls_natA ,order)) (q `(Lsyl blr_knownNat (iand ,a anrl))) (q8 `(sylc pAddNat ,q ,(n 8))) (from `(Lsyl blr_knownFrom (iand ,a anrl))) (to `(Lsyl blr_knownTo (iand ,a anr)))
					(end (λ (k) `(Lsyl blr_fieldNat (iand ,a ,(n k)))))
					(clear (λ (at ps) `(Lsyl blm_farClear (iand ,(in 1 'anr 'anl) (iand ,at (Lsyl blm_underEnds (iand (iand (iand ,at (sylc pAddNat ,at ,(n 8))) (iand ,(end (field "known")) ,(end (offset "blc_size_arena")))) ,ps))))))))
				`(!! iald x (!! iald w (!! iald v (exp (Lsyl (blk_sameWords blm_addSet xSetS xSetS)
					(iand ,(in 1 'anr 'anr) (iand ,q (iand ,(clear q `(iand ,(fst from) ,(fst to))) ,(clear q8 `(iand ,(snd from) ,(snd to)))))))))))))
		(theorem F blr_countsKnown ((M N A B C O S class)) (str change " -> blr_knownStays M N A") (named `(Lsyl blr_knownFar (iand anl (iand ,(region-far 'anl counts known-span) anr)))))
		(theorem F blr_notNew ((G L K class)) #"(pNat G /\ pNat L) /\ (~ paLT L G /\ K = pAdd u1 L) -> ~ G = K" (proof (by lia :cert (lt ((0 -1) (1 1))))))
		(theorem F blr_upToNew ((G L K class)) #"(pNat G /\ pNat L) /\ (~ paLT L G /\ K = pAdd u1 L) -> ~ paLT K G" (proof (by lia :cert ((0 -1) (1 1)))))
		(define zero-pair (pS (num 0) (num 0)))
		# no name was set in the new block
		(theorem F blr_startKnows ((M N A S L K Y class) (bound x z w r g v set))
			#"((blr_knownStays M N A /\ (pNat L /\ K = pAdd u1 L)) /\ blr_knows M A S L Y) -> blr_knows N A K K (blr_args mz mz Y)"
			(let* ((given (λ steps (apply in (cons 4 (cons 'anl steps))))) (known (in 3 'anr)) (words (on 'anr 'anl)) (block (pth words 'anr 'anr)) (less `(iand (iand ,(fst block) ,(given 'anr 'anl)) (iand ,(snd block) ,(given 'anr 'anr)))))
				`(!! iald x (exp (!! xPut z ,zero-pair (iand
					(Lmpd (Lmpd anlr (Lsyl (!! eal x) (Lsyl (!! blr_knowsAll x w) ,(in 2 'anr)))) (!! opsElim w (exp (Lmpd (Lsyl (!! blr_knownWays r g v) anrl) (!! opsElim r (!! opsElim g (!! opsElim v (exp
						(Lsyl (!! blr_knownAtSet r g v) (iand
							(iand (Lmpd ,(fst words) (Lsyl (blr_staysAt xSetS blm_addSet xSetS) (iand ,(given 'anl) ,known))) (iand ,(pth words 'anr 'anl) (iand ,(fst block) (Lsyl blr_upToNew ,less))))
							(orrd (iand (Lsyl blr_notNew ,less) ,(in 2 'anr)))))))))))))
					(Lsyl (bi2i blr_argsAt) (orld (iand anlr (orrd (iand (La1i blr_argNone) anr)))))))))))
		(theorem F blr_argsSingle ((I X Y class) (bound x z w set)) "blr_single Y -> blr_single (blr_args I X Y)"
			(let* ((no (λ (a b) `(exp (sylc absurd ,a ,b))))
					(rows (λ (p) `(Lsyl (bi1i blr_argsAt) ,p))) (both `(exp (mEqTrd ,(on 'anl 'anr 'anr) (opsSym anrr)))))
				`(!! iald x (!! iald z (!! iald w (exp (Lmpd ,(rows 'anrl) (eord
					(exp (Lmpd ,(rows (on 'anl 'anr 'anr)) (eord
						(exp (Lmpd ,(on 'anl 'anr 'anr) (eord
							(exp (Lmpd ,(on 'anl 'anr 'anr) (eord ,both ,(no 'anrl (on 'anl 'anr 'anl)))))
							(exp (Lmpd ,(on 'anl 'anr 'anr) (eord ,(no (on 'anl 'anr 'anl) 'anrl) ,both))))))
						,(no 'anrl (on 'anl 'anr 'anl)))))
					(exp (Lmpd ,(rows (on 'anl 'anr 'anr)) (eord ,(no (on 'anl 'anr 'anl) 'anrl)
						(exp (Lmpd (iand ,(on 'anl 'anr 'anr) anrr) (Lsyl (!! eal w) (Lsyl (!! eal z) (Lsyl (!! eal x) (Lsyl (!! blr_singleAll x z w) ,(in 3))))))))))))))))))
		(theorem F blr_argsCountNat ((I X Y class) (bound c set)) "blr_countNat Y -> blr_countNat (blr_args I X Y)"
			`(!! iald c (exp (Lmpd (Lsyl (blr_argsKept xSetS) anr) (Lsyl (!! eal c) (Lsyl (!! blr_countNatAll c) anl))))))
		(theorem F blr_argsRoom ((M A I X Y class) (bound t c set)) "blr_room M A Y -> blr_room M A (blr_args I X Y)"
			`(Lmpd (!! blr_roomOut t) (!! opsElim t (exp (Lsyl (!! blr_roomOf t) (iand anrl (Lsyl (!! blr_argsCountNat c) anrr)))))))
		(define next "(pAdd u1 L)")
		(define was (str "(" (word "M" "last_block" "L") #" /\ (pNat L /\ paLT " next " u10000000000))"))
		(define now (str "(" (word "N" "last_block" next) #" /\ " (word "N" "scope" next) ")"))
		(define started #"(pr N (blr_args mz mz Y) e. blr_ranked A /\ blr_grown M N A)")
		(theorem F blr_upNext ((L class)) "pNat L -> ~ paLT (pAdd u1 L) L" (proof (by lia)))
		(theorem F blr_startBook ((M N A B C O S L Y class) (s l set) (bound t x z w r g v c set) (hN "xSet N") (hY "xSet Y"))
			(str "(((" change #" /\ (" was #" /\ " now #")) /\ blr_room M A Y) /\ blr_book M A Y s l) -> " started)
			(let* ((given (in 2)) (change (pth given 'anl)) (order (pth change 'anl)) (was (pth given 'anr 'anl)) (now (pth given 'anr 'anr)) (nat-l (pth was 'anr 'anl)) (nat-k `(sylc pAddNat ,(n 1) ,nat-l)) (block `(iand ,nat-k ,(pth was 'anr 'anr)))
					(book (on 'anr)) (count (fst book)) (last (pth count 'anl 'anr)) (at-count (field "block-count")) (count-word (list (list at-count (+ at-count 8))))
					(wider `(Lmpd (Lsyl (!! blr_roomOut t) anlr) (!! opsElim t (exp (Lsyl blr_widerIn (iand
						(iand anrl (Lmpd anrl (Lsyl (blm_sameLoad blm_addSet xSetS) (iand (Lsyl ,(snd change) anl) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA (Lsyl ,order anl)) ,(n at-count)))
							,(region-far-word `(Lsyl ,order anl) "block-count" (region-far `(Lsyl ,order anl) counts count-word) count-word))))))
						(iand (Lsyl anl (Lsyl anr (Lsyl blm_loadBits anrl))) (Lsyl ordIrrefl (Lsyl anl (Lsyl anr (Lsyl blm_loadBits anrl))))))))))))
				`(iand
					(Lsyl (blr_bookIn hN (blr_argsSet hY)) (iand
						(iand (iand (iand ,(snd now) ,(fst now)) (iand (iand ,nat-k (Lsyl ordIrrefl ,nat-k)) ,block))
							(iand (Lsyl (!! blr_argsSingle x z w) ,(pth book 'anr 'anl))
								(Lsyl (!! blr_startKnows x z w r g v) (iand
									(iand (Lsyl blr_countsKnown ,change) (iand ,(pth count 'anr 'anr 'anl) (Lsyl Taddeq2 (sylc abp_loadUniq ,(fst was) ,last)))) ,(pth book 'anr 'anr)))))
						(Lsyl (!! blr_argsRoom t c) (Lsyl blr_roomMove (iand anlr ,wider)))))
					(iand (Lsyl blr_numberedIn (iand (iand ,(fst was) ,(fst now)) (iand (iand ,nat-l (Lsyl blr_upNext ,nat-l)) ,block))) ,wider))))
		(theorem F blr_startRanked ((M N A B C O S L Y class) (hM "xSet M") (hN "xSet N") (hY "xSet Y"))
			(str "(" change #" /\ (" was #" /\ " now #")) /\ pr M Y e. blr_ranked A -> " started)
			(let ((was `(Lsyl (bi1i (!! blr_rankedIs s l x y hM hY)) anr)))
				(named `(Lmpd ,(fst was) (Lsyl (!! opsElim s (!! opsElim l (exp (!! blr_startBook t x y z r g v c hN hY)))) (iand anl ,(snd was)))))))

		# --What a row that starts a block needs of the sets of a higher rank
		(define news #"((blm_same (blr_counts A) m n /\ blr_blocks m n A Nb) /\ pr m y e. Ev) /\ (pr n (blr_args mz mz y) e. blr_ranked A /\ blr_grown m n A) -> pr n (blr_args mz mz y) e. Ev /\ pr y (pr m n) e. Eh")
		(define newer #"pr y (pr m n) e. Eh /\ pr (blr_args mz mz y) (pr n o) e. Eh -> pr y (pr m o) e. Eh")
		(define renews (str "A. m A. n A. y (" news #") /\ A. m A. n A. o A. y (" newer ")"))
		(def F blr_renews ((A Nb Ev Eh class) (dummy m n o y set)) wff renews)
		(theorem F blr_renewsAll ((A Nb Ev Eh class) (bound m n o y set)) (str "blr_renews A Nb Ev Eh -> " renews) 'Lid)
		(theorem F pub blr_rankedRenews ((A Nb class)) "blr_renews A Nb (blr_ranked A) (blr_later A)"
			(named '(iani
				(!! ax_gen m (!! ax_gen n (!! ax_gen y (iand anrl (Lsyl (bi2i (blr_laterIs xSetS xSetS xSetS)) anrr)))))
				(!! ax_gen m (!! ax_gen n (!! ax_gen o (!! ax_gen y (Lsyl (bi2i (blr_laterIs xSetS xSetS xSetS)) (Lsyl blr_grownThen
					(iand (Lsyl (bi1i (blr_laterIs xSetS xSetS xSetS)) anl) (Lsyl (bi1i (blr_laterIs xSetS xSetS (blr_argsSet xSetS))) anr)))))))))))
	))
