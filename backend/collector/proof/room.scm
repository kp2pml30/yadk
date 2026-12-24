# There is room for the copy of each object that has none
(define-library (backend collector proof room)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof copy) F) backend/collector/proof/copy:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/room"))
		(import-unit F backend/collector/proof/copy:F)

		# --`S` takes places below `N` to 1 number each, and to all below `K`
		(def F local cgp_onto ((S N K class) (dummy j x y set)) wff
			#"A. j A. x A. y (pr j x e. S -> pr j y e. S -> x = y) /\ A. x (word_below K x -> E. j (word_below N j /\ pr j x e. S))")
		(def F local cgp_small ((N class) (dummy s k set)) wff #"A. s A. k (cgp_onto s N k /\ finiteNat k -> ~ paLT N k)")
		(def F local cgp_hits ((R B K C J X class) (dummy u v set)) wff
			#"(pNat X /\ paLT X K) /\ E. u E. v (pr u v e. R /\ (pAdd B X = u /\ pAdd C J = v))")
		(define F (congr-lemmas F '((cgp_small 1 #t) (cgp_onto 3 #t) (cgp_hits 6 #t))))
		(theorem F cgp_funAt ((S N K class) (bound j x y set)) #"cgp_onto S N K -> pr j x e. S -> pr j y e. S -> x = y"
			(named `(Lsyl ,(inst '(j x y)) anl)))
		(theorem F cgp_fun ((S N K class) (j x y set)) #"cgp_onto S N K -> pr j x e. S -> pr j y e. S -> x = y"
			(of-names `((i ,V) (a ,V) (b ,V)) '(imp (cgp_onto S N K) (imp (wcel (pr i a) S) (imp (wcel (pr i b) S) (= a b)))) '(!! cgp_funAt i a b)))
		(theorem F cgp_at ((S N K class) (bound j x set)) #"cgp_onto S N K -> word_below K x -> E. j (word_below N j /\ pr j x e. S)"
			(named '(Lsyl (!! eal x) anr)))
		(define fun-part #"A. j A. x A. y (pr j x e. S -> pr j y e. S -> x = y)")
		(define at-part #"A. x (word_below K x -> E. j (word_below N j /\ pr j x e. S))")
		(theorem F cgp_ontoI ((S N K class) (bound j x y set)) (string-append fun-part #" /\ " at-part " -> cgp_onto S N K") (named 'Lid))
		(theorem F cgp_ontoFun ((S N K class) (bound j x y set)) (string-append "cgp_onto S N K -> " fun-part) (named 'anl))
		(define (put-below i eq) `(!! xPut ,i ,V (iand (mpbird (Lsyl (aneqd (Lsyl bFin (bi1i mSetEq)) word_ltCongL) anr) (Lsyl anl anl)) (sylc xElL (Lsyl ,eq (opsSym anr)) (Lsyl anr anl)))))
		(theorem F cgp_there ((N T class) (a j set) (bound i set)) #"word_below N j /\ pr j a e. T -> E. i (word_below N i /\ pr i a e. T)" (put-below 'i 'xEq1))
		(theorem F cgp_one ((N T class) (n a set) (bound x set)) #"word_below N a /\ pr n a e. T -> E. x (word_below N x /\ pr n x e. T)" (put-below 'x 'xEq2))
		(theorem F cgp_last ((N class) (i set)) #"pNat N /\ word_below (ms N) i -> i = N \/ paLT i N" (proof (by lia :cert ((0 1)))))
		(theorem F cgp_below ((N class) (i set)) #"(pNat N /\ word_below (ms N) i) /\ ~ i = N -> word_below N i"
			'(iand (Lsyl anl anlr) (Lmpd (Lsyl cgp_last anl) (eord (exp (sylc absurd anlr anr)) idd))))
		(theorem F cgp_wider_ ((K M class) (i set)) #"(pNat M /\ K = ms M) /\ word_below M i -> paLT i K" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgp_wider ((K M class) (i set)) #"(pNat M /\ K = ms M) /\ word_below M i -> word_below K i" '(iand anrl cgp_wider_))
		(theorem F cgp_top ((K M class)) #"pNat M /\ K = ms M -> paLT M K" (proof (by lia :cert ((0 -1)))))
		(theorem F cgp_belowNe ((M class) (i set)) #"word_below M i -> ~ i = M" (proof (by lia :cert (lt ((0 1))))))

		# The last place `n` has `x`, and `j` the greatest number `m`: with `x` at `j`, `n` places are enough for those below `m`
		(define (cases p new old) `(Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) ,p) (eord (exp ,new) (exp ,old))))
		(theorem F cgp_setFun ((S N K class) (j x set) (bound a b c set)) #"cgp_onto S N K -> pr a b e. yb_set S j x -> pr a c e. yb_set S j x -> b = c"
			`(exp (exp ,(cases 'anlr
				(cases 'anlr `(mEqTrd ,(snd 'anlr) (opsSym ,(snd 'anr))) `(sylc absurd ,(fst 'anr) ,(fst 'anlr)))
				(cases 'anlr `(sylc absurd ,(fst 'anlr) ,(fst 'anr)) (mps 'cgp_fun (up 4) (snd 'anlr) (snd 'anr)))))))
		(theorem F cgp_moved ((S K class) (bound n m j x i k a set))
			#"((cgp_onto S (ms n) K /\ K = ms m) /\ (finiteNat n /\ finiteNat m)) /\ ((word_below m x /\ pr n x e. S) /\ (word_below (ms n) j /\ pr j m e. S)) -> word_below m a -> E. i (word_below n i /\ pr i a e. yb_set S j x)"
			(let* ((onto '(Lsyl anl (Lsyl anl anl))) (k-is '(Lsyl anr (Lsyl anl anl))) (n-nat '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl)))) (m-nat '(Lsyl indNatCv (Lsyl anr (Lsyl anr anl))))
					(x-low '(Lsyl anl (Lsyl anl anr))) (n-x '(Lsyl anr (Lsyl anl anr))) (j-low '(Lsyl anl (Lsyl anr anr))) (j-m '(Lsyl anr (Lsyl anr anr)))
					(g (λ (p d) `(Lsyl ,p ,(up d))))
					(is (λ (a b) `(sylc xElL (Lsyl xEq1 ,a) ,b))))
				`(exp (Lmpd ,(mps '(!! cgp_at k a) (g onto 1) `(Lsyl cgp_wider (iand (iand ,(g m-nat 1) ,(g k-is 1)) anr)))
					(!! opsElim k (exp (casesd
						# `j` is not the last place, where 1 of the numbers would be the other
						(exp (Lsyl (! cgp_there n _ a j _) (iand
							(Lsyl cgp_below (iand (iand ,(g n-nat 3) ,(g j-low 3))
								(mtd (Lsyl cgp_belowNe ,(g x-low 3)) (exp ,(mps 'cgp_fun (g onto 4) (g n-x 4) (is 'anr (g j-m 4)))))))
							(mpbird (La1i (obl_setAt ,V ,V)) (orld (iand ,same ,(mps 'cgp_fun (g onto 3) (is 'anr '(Lsyl anr anlr)) (g n-x 3))))))))
						(exp (Lsyl (! cgp_there n _ a k _) (iand
							(Lsyl cgp_below (iand (iand ,(g n-nat 3) (Lsyl anl anlr)) anr))
							(mpbird (La1i (obl_setAt ,V ,V)) (orrd (iand
								(mtd (Lsyl cgp_belowNe (Lsyl anr anll)) (exp ,(mps 'cgp_fun (g onto 4) (is 'anr '(Lsyl anr (Lsyl anlr anl))) (g j-m 4))))
								(Lsyl anr anlr))))))))))))))
		(theorem F cgp_smallAt ((N class) (bound s k set)) #"cgp_small N -> cgp_onto s N k /\ finiteNat k -> ~ paLT N k"
			(named '(Lsyl (!! eal k) (!! eal s))))
		(define step-facts #"((cgp_onto s (ms n) K /\ K = ms m) /\ (finiteNat n /\ finiteNat m))")
		(theorem F cgp_step1 ((K class) (bound s t n m j x set))
			(string-append #"cgp_small n /\ (" step-facts #" /\ ((word_below m x /\ pr n x e. s) /\ (word_below (ms n) j /\ pr j m e. s))) -> ~ paLT n m")
			`(!! opsUse t (La1i (abp_setSet ,V (xSetP ,V ,V))) (sylc (!! cgp_smallAt t m) anll (iand
				(mpbird ,(congr 'congr_cgp_onto 'anr same same) (Lsyl
					(Lsyl (!! cgp_ontoI i a b) (iand
						,(all '(i a b) '(Lsyl (!! cgp_setFun i a b) (Lsyl anl (Lsyl anl anl))))
						,(all '(a) '(!! cgp_moved n m j x i k a))))
					anlr))
				(Lsyl anr (Lsyl anr (Lsyl anl anlr)))))))
		(theorem F cgp_step2 ((K class) (bound s n m x set))
			(string-append #"cgp_small n /\ (" step-facts #" /\ ~ E. x (word_below m x /\ pr n x e. s)) -> ~ paLT n m")
			`(sylc (!! cgp_smallAt s m) anl (iand
				(Lsyl
					(Lsyl (!! cgp_ontoI i a b) (iand (Lsyl (!! cgp_ontoFun i a b) (Lsyl anl (Lsyl anl anl)))
						(!! iald a (exp (Lmpd
							,(mps '(!! cgp_at i a) '(Lsyl (Lsyl anl (Lsyl anl anl)) anl) `(Lsyl cgp_wider (iand (iand (Lsyl indNatCv ,(pth 'anl 'anl 'anr 'anr)) ,(pth 'anl 'anl 'anl 'anr)) anr)))
							(!! eximd i (exp (iand
								(Lsyl cgp_below (iand (iand (Lsyl indNatCv ,(pth (up 2) 'anl 'anr 'anl)) anrl)
									(mtd ,(pth (up 2) 'anr) (exp (Lsyl cgp_one (iand ,(at 3 1) (sylc xElL (Lsyl xEq1 anr) (Lsyl anr anlr))))))))
								anrr))))))))
					anr)
				,(pth 'anr 'anl 'anr 'anr))))
		(theorem F cgp_step ((K class) (bound s n m x j set)) (string-append #"cgp_small n /\ " step-facts #" -> ~ paLT n m")
			`(casesd
				(!! opsElim x (exp (Lmpd
					,(mps '(!! cgp_at j m) (pth 'anl 'anr 'anl 'anl) `(iand ,(pth 'anl 'anr 'anr 'anr) (Lsyl cgp_top (iand (Lsyl indNatCv ,(pth 'anl 'anr 'anr 'anr)) ,(pth 'anl 'anr 'anl 'anr)))))
					(!! opsElim j (exp (Lsyl (!! cgp_step1 s t n m j x) (iand (Lsyl anl anll) (iand (Lsyl anr anll) (iand anlr anr)))))))))
				(exp (Lsyl cgp_step2 (iand anll (iand anlr anr))))))
		(theorem F cgp_less ((N K D M class)) #"(pNat N /\ pNat D) /\ (M = pAdd (ms N) D /\ pAdd (ms (ms N)) D = K) -> K = ms M /\ paLT N M" (proof (by lia :cert (((0 -1) (1 -1)) ((0 -1))))))
		(theorem F cgp_smallS ((bound n set)) #"finiteNat n -> cgp_small n -> cgp_small (ms n)"
			(named `(exp ,(all '(s k) `(exp (mtd (La1i (notnot1 tru)) (!! opsElim d (exp
				(!! opsUseNat m (sylc pAddNat (Lsyl pSuccNat (Lsyl indNatCv ,(pth (up 2) 'anl))) (Lsyl indNatCv anrl)) (Lmpd
					(Lsyl cgp_less (iand (iand (Lsyl indNatCv ,(pth (up 3) 'anl)) (Lsyl indNatCv ,(pth (up 1) 'anr 'anl))) (iand anrr (Lsyl anrr anl))))
					(exp (sylc absurd (Lsyl (!! cgp_step s n m x j) (iand ,(pth (up 4) 'anr)
						(iand (iand ,(pth (up 3) 'anr 'anl) anrl) (iand ,(pth (up 4) 'anl) (Lsyl anl anlr))))) anrr))))))))))))
		(theorem F cgp_noneBelow ((j set)) #"~ word_below mz j"
			'(ax_mp tru (mtd (La1i (notnot1 tru)) (exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anrl)) anrr)))))
		(theorem F cgp_small0 () #"cgp_small mz"
			(named `(ax_mp tru ,(all '(s k) `(exp (mtd (La1i (notnot1 tru)) (exp (!! opsUseNat x (La1i pZeroNat)
				(Lmpd ,(mps '(!! cgp_at j x) (pth (up 2) 'anr 'anl) `(iand anrl (mpbird (Lsyl word_ltCongL anrr) anlr)))
					(!! opsElim j (exp (sylc absurd (La1i cgp_noneBelow) anrl))))))))))))
		(theorem F cgp_smallAll ((N class)) #"pNat N -> cgp_small N"
			`(!! interpInd x y congr_cgp_small congr_cgp_small congr_cgp_small congr_cgp_small cgp_small0
				(exp (sylc cgp_smallS (bytes_catFin anl ,same) anr))))

		# --The set of a class of pairs that has 1 number for each place: the number 0 is at those with none
		(def F local cgp_map ((R B K C N class) (dummy j x y set)) class
			#"relationClass j x (word_below N j /\ (cgp_hits R B K C j x \/ ~ E. y cgp_hits R B K C j y /\ x = mz))")
		(theorem F cgp_mapAt ((R B K C N class) (j x set) (bound y set))
			#"bytes_at (cgp_map R B K C N) j x <-> word_below N j /\ (cgp_hits R B K C j x \/ ~ E. y cgp_hits R B K C j y /\ x = mz)"
			(let ((hits (λ (x) (congr 'congr_cgp_hits same same same same '(Lsyl (bi2i mSetEq) anl) x))))
				`(!! relationAt a b (exp (aneqd (aneqd (Lsyl bFin anl) (Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anl)))
					(oreqd ,(hits '(Lsyl (bi2i mSetEq) anr)) (aneqd (noteqd (!! exeqd y ,(hits same))) (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr)))))))))
		(theorem F cgp_sameSum ((B X Y U W class)) #"(pNat B /\ (pNat X /\ pNat Y)) /\ (U = W /\ (pAdd B X = U /\ pAdd B Y = W)) -> X = Y" (proof (by lia :cert ((2 -1) (1 1) (0 1)))))
		(def F local cgp_inj ((R class) (dummy x y z set)) wff #"A. x A. y A. z (pr x z e. R -> pr y z e. R -> x = y)")
		(theorem F cgp_injAt ((R class) (bound x y z set)) #"cgp_inj R -> pr x z e. R -> pr y z e. R -> x = y" (inst '(x y z)))
		(theorem F cgp_hitsE ((R B K C J X class) (bound u v set))
			#"cgp_hits R B K C J X -> (pNat X /\ paLT X K) /\ E. u E. v (pr u v e. R /\ (pAdd B X = u /\ pAdd C J = v))" (named 'Lid))
		(theorem F cgp_hitsI ((R B K C J X class) (bound u v set))
			#"(pNat X /\ paLT X K) /\ (pr u v e. R /\ (pAdd B X = u /\ pAdd C J = v)) -> cgp_hits R B K C J X"
			(named `(iand anl ,(ex '(u v) 'anr))))
		(theorem F cgp_hitsFun ((R B K C class) (j a b set) (bound x y z w set))
			#"pNat B /\ cgp_inj R -> cgp_hits R B K C j a -> cgp_hits R B K C j b -> a = b"
			(let ((a (at 3 1)) (b (at 3 2)))
				`(exp (exp (Lmpd (Lsyl anr (Lsyl (!! cgp_hitsE x z) anlr)) ,(elim '(x z) `(Lmpd (Lsyl anr (Lsyl (!! cgp_hitsE y w) anlr)) ,(elim '(y w)
					`(Lsyl cgp_sameSum (iand
						(iand ,(pth (up 4) 'anl) (iand (Lsyl anl (Lsyl anl (Lsyl (!! cgp_hitsE x z) ,(at 4 1)))) (Lsyl anl (Lsyl anl (Lsyl (!! cgp_hitsE x z) ,(at 4 2))))))
						(iand
							,(mps '(!! cgp_injAt x y z) (pth (up 4) 'anr) (fst (at 4 3)) `(sylc xElL (Lsyl xEq2 (mEqTrd (opsSym ,(snd (snd (at 4 4)))) ,(snd (snd (at 4 3))))) ,(fst (at 4 4))))
							(iand ,(fst (snd (at 4 3))) ,(fst (snd (at 4 4)))))))))))))))
		(theorem F cgp_hitsSome ((R B K C class) (j a set) (bound y set)) #"cgp_hits R B K C j a -> E. y cgp_hits R B K C j y"
			`(!! xPut y ,V (mpbird ,(congr 'congr_cgp_hits same same same same same 'anr) anl)))
		(theorem F cgp_mapSeq ((R B K C N class) (bound x y z w set)) #"pNat N /\ (pNat B /\ cgp_inj R) -> seq_of (cgp_map R B K C N) N seq_univ"
			(named `(iand
				(iand
					(iand (iand anl (La1i (!! ax_gen t bytes_cleanRel)))
						(!! iald i (exp (casesd
							(!! opsElim y (exp (!! xPut b ,V (Lsyl (bi2i (!! cgp_mapAt y)) (iand (Lsyl anr anll)
								(orld (mpbird ,(congr 'congr_cgp_hits same same same same same 'anr) anlr)))))))
							(exp (!! xPut b ,(num 0) (Lsyl (bi2i (!! cgp_mapAt y)) (iand (Lsyl anr anll) (orrd (iand anlr anr))))))))))
					(!! iald i (!! iald b (exp (iand (Lsyl anl (Lsyl (bi1i (!! cgp_mapAt y)) anr)) (La1i seq_univAt))))))
				(!! iald i (!! iald b (!! iald c (exp (exp (Lsyl (bi1i mSetEq) (Lmpd (Lsyl anr (Lsyl (bi1i (!! cgp_mapAt y)) anlr)) (eord
					(exp (Lmpd (Lsyl anr (Lsyl (bi1i (!! cgp_mapAt y)) anlr)) (eord
						(exp ,(mps '(!! cgp_hitsFun x y z w) '(Lsyl anr (Lsyl anll anll)) 'anlr 'anr))
						(exp (sylc absurd anrl (Lsyl cgp_hitsSome anlr))))))
					(exp (Lmpd (Lsyl anr (Lsyl (bi1i (!! cgp_mapAt y)) anlr)) (eord
						(exp (sylc absurd (Lsyl anl anlr) (Lsyl cgp_hitsSome anr)))
						(exp (mEqTrd (Lsyl anr anlr) (opsSym anrr)))))))))))))))))

		(def F local cgp_takes ((R B K C N class) (dummy x y set)) wff #"A. x (seq_win B K x -> E. y (pr x y e. R /\ seq_win C N y))")
		(theorem F cgp_takesAt ((R B K C N class) (bound x y set)) #"cgp_takes R B K C N -> seq_win B K x -> E. y (pr x y e. R /\ seq_win C N y)" (named '(!! eal x)))
		(theorem F cgp_mapOnto ((R B K C N class))
			#"(pNat N /\ (pNat B /\ cgp_inj R)) /\ cgp_takes R B K C N -> cgp_onto (cgp_map R B K C N) N K"
			`(Lsyl (!! cgp_ontoI j x y) (iand
				(Lsyl ,(all '(j x y) `(exp (exp (Lsyl (bi2i mSetEq) ,(mps 'seq_unique '(Lsyl (!! cgp_mapSeq p q r t) anll) '(Lsyl (bi2i xEdge) anlr) '(Lsyl (bi2i xEdge) anr)))))) anl)
				(!! iald x (exp (!! opsUseNat p (sylc pAddNat ,(pth 'anl 'anl 'anr 'anl) (Lsyl indNatCv anrl)) (Lmpd
					,(mps '(!! cgp_takesAt p y) '(Lsyl anr anll) `(!! xPut j ,V (iand
						(mpbird (Lsyl (aneqd (Lsyl bFin (bi1i mSetEq)) word_ltCongL) anr) (Lsyl anr anll))
						(mEqTrd (Lsyl Taddeq2 anr) (opsSym (Lsyl anrr anl))))))
					(!! opsElim y (exp (Lmpd anrr (!! eximd j (exp (iand anrl (Lsyl (bi1i xEdge) (Lsyl (bi2i (!! cgp_mapAt y)) (iand anrl (orld
						(Lsyl (!! cgp_hitsI p y) (iand
							(iand (Lsyl indNatCv ,(fst (at 4 1))) ,(snd (at 4 1)))
							(iand ,(fst (at 4 3)) (iand (opsSym ,(snd (at 4 2))) anrr)))))))))))))))))))))
		(theorem F pub cgc_pigeon ((B K C N R class) (bound x y z set))
			#"(pNat B /\ pNat K) /\ (pNat C /\ pNat N) -> A. x (seq_win B K x -> E. y (pr x y e. R /\ seq_win C N y)) /\ A. x A. y A. z (pr x z e. R -> pr y z e. R -> x = y) -> ~ paLT N K"
			(let ((known `(iand (Lsyl anr (Lsyl anr anl)) (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anr anr)))))
				`(exp (!! opsUse s (Lsyl seq_materialize (Lsyl (!! cgp_mapSeq p q r t) ,known)) (!! opsUseNat k (Lsyl (Lsyl anr anl) anll)
					(mpbid (noteqd (Lsyl ordLtCongR anrr)) (sylc (!! cgp_smallAt s k) (Lsyl cgp_smallAll (Lsyl (Lsyl anr (Lsyl anr anl)) anll)) (iand
						(mpbird ,(congr 'congr_cgp_onto 'anlr same 'anrr) (Lsyl cgp_mapOnto (Lsyl (iand ,known (Lsyl anl anr)) anll)))
						anrl))))))))
		))
