# There is room for the copy of each object that has none
(define-library (backend collector proof room)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof facts) F inv) backend/collector/proof/facts:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/room"))
		(import-unit F backend/collector/proof/facts:F)
		(define str string-append)
		(define inv backend/collector/proof/facts:inv)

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

		# --The object `V` has the `M` octets at `U`, and its copy those at `Q`; `W`, which has none, is to have it at `G`
		(def F local cgr_none ((F W class) (dummy n set)) wff #"~ E. n pr W n e. F")
		(def F local cgr_put ((F W G V R B Q M class) (dummy n set)) wff #"E. n (pr V n e. F /\ cgc_tile n R B Q M) \/ V = W /\ Q = G")
		(def F local cgr_row ((I F W G V Q M U R B S D class)) wff #"(cgc_obj I V R B S D /\ cgc_tile V R B U M) /\ cgr_put F W G V R B Q M")
		(def F local cgr_piece ((I F W G V Q M U class) (dummy r b s d set)) wff #"E. r E. b E. s E. d cgr_row I F W G V Q M U r b s d")
		(def F local cgr_at ((I F W G X Y class) (dummy v q m u i set)) wff
			#"E. v E. q E. m E. u E. i (cgr_piece I F W G v q m u /\ (word_below m i /\ (pAdd q i = X /\ pAdd u i = Y)))")
		(def F local cgr_rel ((I F W G class) (dummy x y set)) class #"relationClass x y (cgr_at I F W G x y)")
		(define F (congr-lemmas F '((cgc_obj 6 #t) (cgr_none 2 #t) (cgr_piece 8 #t) (cgr_at 6 #t))))
		(define ctx (str inv #" /\ cgr_none F W"))
		(theorem F cgr_noneE ((F W class) (bound n set)) #"cgr_none F W -> ~ E. n pr W n e. F" 'Lid)
		(theorem F cgr_putE ((F W G V R B Q M class) (bound n set)) #"cgr_put F W G V R B Q M -> E. n (pr V n e. F /\ cgc_tile n R B Q M) \/ V = W /\ Q = G" 'Lid)
		(theorem F cgr_pieceE ((I F W G V Q M U class) (bound r b s d set)) #"cgr_piece I F W G V Q M U -> E. r E. b E. s E. d cgr_row I F W G V Q M U r b s d" 'Lid)
		(theorem F cgr_pieceI ((I F W G V Q M U class) (bound r b s d set)) #"cgr_row I F W G V Q M U r b s d -> cgr_piece I F W G V Q M U" (named (ex '(r b s d) 'Lid)))
		(theorem F cgr_atE ((I F W G X Y class) (bound v q m u i set))
			#"cgr_at I F W G X Y -> E. v E. q E. m E. u E. i (cgr_piece I F W G v q m u /\ (word_below m i /\ (pAdd q i = X /\ pAdd u i = Y)))" 'Lid)
		(theorem F cgr_noneAt ((F W class) (v a set)) #"cgr_none F W /\ pr v a e. F -> ~ v = W"
			`(mtd (Lsyl (!! cgr_noneE n) anl) (exp (!! xPut n ,V (sylc xElL (Lsyl xEq2 (opsSym anr)) (sylc xElL (Lsyl xEq1 anlr) (Lsyl anr anll)))))))

		(define row1 "cgr_row I F W G v q m u r b s d")
		(define row2 "cgr_row I F W G v p l k c f t e")
		(define olds '(Lsyl cgi_olds anl))
		(define sound '(Lsyl cgi_sound (Lsyl cgi_facts anl)))
		(define map '(Lsyl cgi_map anl))
		(define (from d p) `(Lsyl ,p ,(up d)))
		(theorem F cgr_nat1 ((U L C A I F O P T E X Y S G W class) (bound v r b s d q m n h set)) (str ctx #" /\ cgc_obj I v r b s d -> pNat b")
			`(Lsyl anl ,(mps '(!! cgi_objTile v r b s d q m h n) (from 1 olds) 'anr)))
		(theorem F cgr_same ((U L C A I F O P T E X Y S G W class) (bound v r b s d c f t e q m u p l k n h set)) (str ctx " -> " row1 " -> " row2 #" -> q = p /\ u = k")
			(let* ((nat (λ (d) `(Lsyl (!! cgr_nat1 v r b s d q m n h) (iand ,(up d) ,(pth (at d 1) 'anl 'anl)))))
					(kinds (λ (d eq a b) (mps 'cgi_objTiles `(iand ,(from d sound) (iand ,(nat d) ,eq)) a b)))
					(ob (λ (d i) (pth (at d i) 'anl 'anl)))
					(pr (λ (d i) (fst (at d i)))) (tl (λ (d i) (snd (at d i))))
					(not-new (λ (d i j) `(sylc absurd (Lsyl cgr_noneAt (iand ,(from d 'anr) ,(pr d i))) ,(fst (at d j))))))
				`(exp (exp (iand
					(Lmpd (Lsyl (!! cgr_putE n) ,(snd (at 2 1))) (eord
						,(elim '(n) `(Lmpd (Lsyl (!! cgr_putE h) ,(snd (at 3 2))) (eord
							,(elim '(h) (fst (kinds 4 (mps '(!! cgi_mapFun v n h) (from 4 map) (pr 4 3) (pr 4 4)) `(iand ,(ob 4 1) ,(tl 4 3)) `(iand ,(ob 4 2) ,(tl 4 4)))))
							(exp ,(not-new 4 3 4)))))
						(exp (Lmpd (Lsyl (!! cgr_putE h) ,(snd (at 3 2))) (eord
							,(elim '(h) (not-new 4 4 3))
							(exp (mEqTrd ,(snd (at 4 3)) (opsSym ,(snd (at 4 4))))))))))
					,(fst (kinds 2 same (fst (at 2 1)) (fst (at 2 2)))))))))
		(define (rows body)
			`(exp (exp (Lmpd (Lsyl (!! cgr_pieceE r b s d) ,(at 2 1)) ,(elim '(r b s d) `(Lmpd (Lsyl (!! cgr_pieceE c f t e) ,(at 3 2)) ,(elim '(c f t e) body)))))))
		(theorem F cgr_sameAt ((U L C A I F O P T E X Y S G W class) (bound v q m u p l k set)) (str ctx #" -> cgr_piece I F W G v q m u -> cgr_piece I F W G v p l k -> q = p /\ u = k")
			(rows (mps '(!! cgr_same v r b s d c f t e q m u p l k n h) (up 4) (at 4 3) (at 4 4))))
		(theorem F cgr_clear ((I F W G O P class) (bound v q m u a p l k set))
			#"cgc_apart I O P -> cgr_piece I F W G v q m u -> cgr_piece I F W G a p l k -> ~ v = a -> obl_clear u m k l"
			(rows (mps '(!! cgi_apartClear v r b s d u m a c f t e k l) (up 4) (fst (at 4 3)) (fst (at 4 4)))))
		(theorem F cgr_in ((I F W G O P class) (bound v q m u set)) #"cgc_apart I O P -> cgr_piece I F W G v q m u -> (pNat u /\ pNat m) /\ (~ paLT u O /\ ~ paLT P (pAdd u m))"
			`(exp (Lmpd (Lsyl (!! cgr_pieceE r b s d) anr) ,(elim '(r b s d)
				`(iand (Lsyl anr (Lsyl cgi_tileNat (Lsyl anlr anr))) ,(mps '(!! cgi_apartIn v r b s d u m) (up 2) (fst (at 2 2))))))))

		(theorem F cgr_shift ((U K I Z class)) #"U = K /\ pAdd U I = Z -> pAdd K I = Z" '(mEqTrd (Lsyl Taddeq1 (opsSym anl)) anr))
		(theorem F cgr_inj ((U L C A I F O P T E X Y S G W class) (Z M N class) (bound v q m u i a p l k j set)) (str ctx " -> cgr_at I F W G M Z -> cgr_at I F W G N Z -> M = N")
			(let* ((pc (λ (d i) (fst (at d i)))) (lo (λ (d i) (fst (snd (at d i))))) (xs (λ (d i) (pth (at d i) 'anr 'anr 'anl))) (ys (λ (d i) (pth (at d i) 'anr 'anr 'anr)))
					(apart '(Lsyl cgi_apart (Lsyl cgi_facts anl)))
					(eqs (mps '(!! cgr_sameAt v q m u p l k) (up 5) (pc 5 3) `(mpbird ,(congr 'congr_cgr_piece same same same same (at 5 5) same same same) ,(pc 5 4))))
					(low (λ (i) (fst (mps (if (= i 3) '(!! cgr_in v q m u) '(!! cgr_in a p l k)) (from 5 apart) (pc 5 i))))))
				`(exp (exp (Lmpd (Lsyl (!! cgr_atE v q m u i) ,(at 2 1)) ,(elim '(v q m u i) `(Lmpd (Lsyl (!! cgr_atE a p l k j) ,(at 3 2)) ,(elim '(a p l k j)
					`(casesd
						(exp (mEqTrd (opsSym ,(xs 5 3)) (mEqTrd
							(sylc pAddEq ,(fst eqs) (Lsyl cgp_sameSum (iand
								(iand ,(fst (low 3)) (iand (Lsyl indNatCv ,(fst (lo 5 3))) (Lsyl indNatCv ,(fst (lo 5 4)))))
								(iand (mEqTrd ,(ys 5 3) (opsSym ,(ys 5 4))) (iand ,same (Lsyl cgr_shift (iand (opsSym ,(snd eqs)) ,same)))))))
							,(xs 5 4))))
						(exp (sylc absurd
							,(mps 'cgi_clearNot `(iand ,(mps '(!! cgr_clear v q m u a p l k) (from 5 apart) (pc 5 3) (pc 5 4) (at 5 5)) (iand ,(fst (low 3)) ,(fst (low 4))))
								`(iand ,(lo 5 3) ,(ys 5 3)))
							(iand ,(lo 5 4) ,(ys 5 4)))))))))))))

		# --Windows
		(theorem F cgr_winLe ((A K X class)) #"(pNat A /\ pNat X) /\ (~ paLT X A /\ paLT X (pAdd A K)) -> paLT A (ms X)" (proof (by lia :cert ((0 1)))))
		(theorem F cgr_winAt ((A K X J class)) #"((pNat A /\ (pNat X /\ pNat K)) /\ (~ paLT X A /\ paLT X (pAdd A K))) /\ (pNat J /\ pAdd (ms A) J = ms X) -> paLT J K /\ pAdd A J = X" (proof (by lia :cert (((0 1) (2 1)) ((0 1))))))
		(theorem F cgr_winI ((A K class) (x set)) #"(pNat A /\ (pNat x /\ pNat K)) /\ (~ paLT x A /\ paLT x (pAdd A K)) -> seq_win A K x"
			(named `(Lmpd (Lsyl cgr_winLe (iand (iand anll (Lsyl anl anlr)) anr)) (!! opsElim j (exp (!! xPut i ,V
				(Lmpd (Lsyl cgr_winAt (iand anll (iand (Lsyl indNatCv (Lsyl anl anlr)) (Lsyl anr anlr))))
					(exp (iand
						(iand (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) anlr)) (Lsyl anl (Lsyl anlr anl))) (mpbird (Lsyl word_ltCongL anlr) anrl))
						(mEqTrd (Lsyl Taddeq2 anlr) anrr))))))))))
		(theorem F cgr_winE ((A K class) (x set) (bound j set)) #"seq_win A K x -> E. j (word_below K j /\ pAdd A j = x)" 'Lid)
		(theorem F cgr_winNat_ ((A K class) (x j set)) #"pNat A /\ (word_below K j /\ pAdd A j = x) -> pNat x /\ (~ paLT x A /\ paLT x (pAdd A K))" (proof (by lia :cert (#false (((0 1)) ((0 -1) (1 1)))))))
		(theorem F cgr_winNat ((A K class) (x set)) #"pNat A /\ seq_win A K x -> pNat x /\ (~ paLT x A /\ paLT x (pAdd A K))"
			(named `(Lmpd anr (!! opsElim j (exp (Lsyl cgr_winNat_ (iand anll anr)))))))

		# --Each place from `T` up to the end of the new copy has 1 of the old half
		(theorem F cgr_relAt ((I F W G class) (x y set)) #"bytes_at (cgr_rel I F W G) x y <-> cgr_at I F W G x y"
			`(!! relationAt a b (exp ,(congr 'congr_cgr_at same same same same '(Lsyl (bi2i mSetEq) anl) '(Lsyl (bi2i mSetEq) anr)))))
		(theorem F cgr_atI ((I F W G Q M U X Y class) (v j set))
			#"((pNat Q /\ (pNat M /\ pNat U)) /\ cgr_piece I F W G v Q M U) /\ (word_below M j /\ (pAdd Q j = X /\ pAdd U j = Y)) -> cgr_at I F W G X Y"
			(let ((q (λ (d) `(mEqTrd ,(at d 5) ,(snd (at d 1))))) (m (λ (d) `(mEqTrd ,(at d 6) ,(snd (at d 2))))) (u (λ (d) `(mEqTrd ,(at d 7) ,(snd (at d 3))))))
				(named `(!! opsUseNat a ,(pth 'anl 'anl 'anl) (!! opsUseNat b ,(from 1 (pth 'anl 'anl 'anr 'anl)) (!! opsUseNat e ,(from 2 (pth 'anl 'anl 'anr 'anr))
					(!! xPut c ,V (!! xPut q ,V (!! xPut m ,V (!! xPut u ,V (!! xPut i ,V (iand
						(mpbird ,(congr 'congr_cgr_piece same same same same (at 8 4) (q 8) (m 8) (u 8)) ,(from 8 'anlr))
						(iand
							(mpbird (aneqd (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) (bitrd (Lsyl word_ltCongL anr) (Lsyl ordLtCongR ,(m 8)))) ,(from 8 (pth 'anr 'anl)))
							(iand (mEqTrd (sylc pAddEq ,(q 8) anr) ,(from 8 (pth 'anr 'anr 'anl))) (mEqTrd (sylc pAddEq ,(u 8) anr) ,(from 8 (pth 'anr 'anr 'anr)))))))))))))))))
		(theorem F cgr_old_ ((O N P U M class) (y j set))
			#"(((pNat O /\ pNat N) /\ pAdd O N = P) /\ ((pNat U /\ pNat M) /\ (~ paLT U O /\ ~ paLT P (pAdd U M)))) /\ (word_below M j /\ pAdd U j = y) -> ~ paLT y O /\ paLT y (pAdd O N)" (proof (by lia :cert (((2 1) (1 1)) ((1 -1) (3 1) (4 1) (0 -1))))))
		(theorem F cgr_exY ((I F W G O N class) (x a set) (bound y set)) #"cgr_at I F W G x a /\ seq_win O N a -> E. y (cgr_at I F W G x y /\ seq_win O N y)"
			`(!! xPut y ,V (mpbird (aneqd ,(congr 'congr_cgr_at same same same same same 'anr) (Lsyl seq_winCong (Lsyl (bi1i mSetEq) anr))) anl)))
		(theorem F cgr_into ((I F W G O P N Q M U class) (v j x set) (bound y set))
			#"(((pNat O /\ pNat N) /\ pAdd O N = P) /\ (((pNat Q /\ (pNat M /\ pNat U)) /\ (~ paLT U O /\ ~ paLT P (pAdd U M))) /\ cgr_piece I F W G v Q M U)) /\ (word_below M j /\ pAdd Q j = x) -> E. y (cgr_at I F W G x y /\ seq_win O N y)"
			(let ((bounds (pth 'anl 'anr 'anl)))
				`(!! opsUseNat a (sylc pAddNat ,(pth bounds 'anl 'anr 'anr) (Lsyl indNatCv (Lsyl anl anrl))) (Lsyl (!! cgr_exY y) (iand
					(Lsyl cgr_atI (iand ,(from 1 `(iand (Lsyl anl ,bounds) ,(pth 'anl 'anr 'anr))) (iand (Lsyl anl anlr) (iand (Lsyl anr anlr) (opsSym anrr)))))
					(Lsyl cgr_winI (iand
						(iand ,(from 1 (pth 'anl 'anl 'anl 'anl)) (iand (Lsyl indNatCv anrl) ,(from 1 (pth 'anl 'anl 'anl 'anr))))
						(Lsyl cgr_old_ (iand
							,(from 1 `(iand anll (iand (iand ,(pth bounds 'anl 'anr 'anr) ,(pth bounds 'anl 'anr 'anl)) (Lsyl anr ,bounds))))
							(iand (Lsyl anl anlr) (opsSym anrr)))))))))))
		(define old-half #"((pNat O /\ pNat N) /\ pAdd O N = P)")
		(define some #"E. y (cgr_at I F W G x y /\ seq_win O N y)")
		(theorem F cgr_putOld ((F W G V R B Q M class) (bound n set)) #"pr V n e. F /\ cgc_tile n R B Q M -> cgr_put F W G V R B Q M" (named '(orld (!! iex n))))
		(theorem F cgr_putNew ((F W G R B M class)) #"cgr_put F W G W R B G M" (named '(ax_mp tru (orrd (La1i (iani mEqId mEqId))))))
		(theorem F cgr_copyE ((I F V N R B S D Q M class)) #"cgc_copy I F V N R B S D Q M -> (pr V N e. F /\ cgc_obj I V R B S D) /\ cgc_tile N R B Q M" 'Lid)
		(theorem F cgr_natG ((U L C A I F O P T E X Y S G class)) (str inv " -> pNat G") (named '(Lsyl (!! eex k (Lsyl anl anll)) (!! cgi_free k))))
		(theorem F cgr_takeOld ((U L C A I F O P T E X Y S G W N class) (bound v n r b s d q m x y u l h g j set))
			(str "(" ctx #") /\ " old-half #" -> cgc_copy I F v n r b s d q m /\ seq_win q m x -> " some)
			(let* ((ob (λ (d) (pth (at d 2) 'anl 'anl 'anr)))
					(copy '(Lsyl cgr_copyE anrl)) (obj `(Lsyl anr (Lsyl anl ,copy))) (nat-b `(Lsyl (!! cgr_nat1 v r b s d q m n h) (iand anll ,obj)))
					(at-n `(Lsyl anr ,copy))
					(tile `(mpbid ,(congr 'congr_cgc_tile same same same same (fst (mps 'cgi_tileSize (from 1 nat-b) `(iand anr ,(from 1 at-n))))) anr)))
				`(exp (Lmpd (Lsyl anr ,(mps '(!! cgi_objTile v r b s d u l h g) '(Lsyl cgi_olds (Lsyl anl anll)) obj)) ,(elim '(u l)
					`(Lmpd (Lsyl (!! cgr_winE j) (Lsyl anr anlr)) ,(elim '(j) `(Lsyl (!! cgr_into y) (iand (iand ,(from 1 (from 1 (from 1 'anr))) (iand
						(iand (iand ,(from 1 `(Lsyl anl (Lsyl anr (Lsyl cgi_tileNat ,(from 1 at-n))))) (iand ,(from 1 `(Lsyl anr (Lsyl anr (Lsyl cgi_tileNat ,tile)))) ,(from 1 `(Lsyl anl (Lsyl anr (Lsyl cgi_tileNat ,tile))))))
							,(from 1 (mps '(!! cgi_apartIn v r b s d u m) '(Lsyl cgi_apart (Lsyl cgi_facts (Lsyl anl (Lsyl anl anll)))) `(iand ,(from 1 obj) ,tile))))
						(Lsyl (!! cgr_pieceI r b s d) (iand (iand ,(from 2 obj) ,(from 1 tile)) (Lsyl (!! cgr_putOld n) (iand ,(from 2 `(Lsyl anl (Lsyl anl ,copy))) ,(from 2 at-n))))))) anr)))))))))
		(define new #"(cgc_obj I w r b s d /\ cgc_tile w r b u m)")
		(theorem F cgr_takeNew ((U L C A I F O P T E X Y S G N class) (bound w r b s d x y u m j set))
			(str "((" inv #" /\ cgr_none F w) /\ " old-half #") /\ " new #" -> seq_win G m x -> E. y (cgr_at I F w G x y /\ seq_win O N y)")
			(let ((tile '(Lsyl anr anlr)))
				`(exp (Lmpd (Lsyl (!! cgr_winE j) anr) ,(elim '(j) `(Lsyl (!! cgr_into y) (iand (iand ,(from 2 'anlr) (iand
					(iand (iand ,(from 2 '(Lsyl cgr_natG (Lsyl anl anll))) ,(from 1 `(iand (Lsyl anr (Lsyl anr (Lsyl cgi_tileNat ,tile))) (Lsyl anl (Lsyl anr (Lsyl cgi_tileNat ,tile))))))
						,(from 1 (mps '(!! cgi_apartIn w r b s d u m) '(Lsyl cgi_apart (Lsyl cgi_facts (Lsyl anl (Lsyl anl anll)))) 'anlr)))
					(Lsyl (!! cgr_pieceI r b s d) (iand ,(from 1 'anlr) (La1i cgr_putNew))))) anr)))))))
		(theorem F cgr_top ((T G M L class) (x set)) #"((pNat T /\ pNat G) /\ (pNat M /\ pNat L)) /\ (pAdd (ms T) L = ms (pAdd G M) /\ (pNat x /\ paLT x (pAdd T L))) -> paLT x (pAdd G M)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgr_takes ((U L C A I F O P T E X Y S G N K class) (bound w r b s d x y u m v n c f t e q l set))
			(str "(((" inv #" /\ cgr_none F w) /\ " old-half #") /\ " new #") /\ (pNat T /\ (pNat K /\ pAdd (ms T) K = ms (pAdd G m))) -> seq_win T K x -> E. y (cgr_at I F w G x y /\ seq_win O N y)")
			(let ((inv '(Lsyl anl (Lsyl anl anll))) (in '(Lsyl cgr_winNat (iand (Lsyl anl anlr) anr))))
				`(exp (casesd
					(exp (Lmpd ,(mps '(!! cgi_copyOctet v n c f t e q l x) `(Lsyl cgi_copies ,(from 2 inv)) `(iand (Lsyl anl ,(from 1 in)) (iand (Lsyl anl (Lsyl anr ,(from 1 in))) anr)))
						,(elim '(v n c f t e q l) (mps '(!! cgr_takeOld v n c f t e q l x y u m r b s) (from 3 'anll) 'anr))))
					(exp ,(mps '(!! cgr_takeNew w r b s d x y u m n) (from 2 'anl) `(Lsyl cgr_winI (iand
						(iand (Lsyl cgr_natG ,(from 2 inv)) (iand (Lsyl anl ,(from 1 in)) (Lsyl anr (Lsyl anr (Lsyl cgi_tileNat ,(from 2 (pth 'anl 'anr 'anr)))))))
						(iand anr (Lsyl cgr_top (iand
							(iand (iand ,(from 2 (pth 'anr 'anl)) (Lsyl cgr_natG ,(from 2 inv))) (iand (Lsyl anr (Lsyl anr (Lsyl cgi_tileNat ,(from 2 (pth 'anl 'anr 'anr))))) ,(from 2 (pth 'anr 'anr 'anl))))
							(iand ,(from 2 (pth 'anr 'anr 'anr)) (iand (Lsyl anl ,(from 1 in)) (Lsyl anr (Lsyl anr ,(from 1 in))))))))))))))))
		(theorem F cgr_relI ((I F W G class) (x y set)) #"cgr_at I F W G x y -> pr x y e. cgr_rel I F W G" '(Lsyl (bi1i xEdge) (bi2i cgr_relAt)))
		(theorem F cgr_relE ((I F W G class) (x y set)) #"pr x y e. cgr_rel I F W G -> cgr_at I F W G x y" '(Lsyl (bi1i cgr_relAt) (bi2i xEdge)))
		(theorem F cgr_relInj ((U L C A I F O P T E X Y S G W class) (x y z set)) (str ctx " -> pr x z e. cgr_rel I F W G -> pr y z e. cgr_rel I F W G -> x = y")
			`(exp (exp ,(mps '(!! cgr_inj v q m u i a p l k j) (up 2) '(Lsyl cgr_relE anlr) '(Lsyl cgr_relE anr)))))

		(theorem F cgr_end ((T G M X Y S class)) (str #"(pNat T /\ (pNat G /\ pNat M)) /\ (" #"(pNat X /\ pNat Y) /\ (pAdd X Y = S /\ (~ paLT X T /\ ~ paLT G S))" ") -> paLT T (ms (pAdd G M))") (proof (by lia :cert ((1 1) (0 1) (2 1)))))
		(theorem F cgr_fits ((T G M N K L E class)) #"((pNat T /\ (pNat G /\ pNat M)) /\ (pNat N /\ (pNat K /\ pNat L))) /\ ((pAdd (ms T) L = ms (pAdd G M) /\ pAdd T K = E) /\ (~ paLT K N /\ ~ paLT N L)) -> ~ paLT E (pAdd G M)" (proof (by lia :cert ((0 -1) (1 1) (3 1) (2 1)))))
		(define halves #"((pNat O /\ pNat n) /\ (pNat T /\ pNat m)) /\ (((pAdd O n = P /\ pAdd T m = E) /\ (~ paLT m n /\ cgc_off O n T E)) /\ ((mem_raw_readable U O n /\ mem_raw_readable U T m) /\ (~ paLT T C /\ ~ paLT u800000000000 E)))")
		(theorem F cgr_halves ((U L C A I F O P T E X Y S G class) (bound n m set)) (str inv " -> E. n E. m (" halves ")") '(Lsyl Lid cgi_halves))
		(theorem F cgr_room ((U L C A I F O P T E X Y S G class) (bound w r b s d u m g k l x y z set))
			(str inv #" /\ ((cgc_obj I w r b s d /\ cgr_none F w) /\ cgc_tile w r b u m) -> ~ paLT E (pAdd G m)")
			(let* ((nat-m '(Lsyl anr (Lsyl anr (Lsyl cgi_tileNat anrr)))) (nat-g '(Lsyl cgr_natG anl))
					(h (λ steps (apply pth (cons (at 2 2) steps)))) (nat-t (h 'anl 'anr 'anl)))
				`(Lmpd (Lsyl (!! cgr_halves g k) anl) ,(elim '(g k)
					`(Lmpd (Lsyl cgr_end (iand (iand ,(pth 'anr 'anl 'anr 'anl) (iand ,(from 1 nat-g) ,(from 1 nat-m))) (Lsyl cgi_places anll))) ,(elim '(l)
						`(Lsyl cgr_fits (iand
							(iand (iand ,(from 1 (pth 'anr 'anl 'anr 'anl)) (iand ,(from 2 nat-g) ,(from 2 nat-m))) (iand ,(from 1 (pth 'anr 'anl 'anl 'anr)) (iand ,(from 1 (pth 'anr 'anl 'anr 'anr)) (Lsyl indNatCv anrl))))
							(iand (iand anrr ,(from 1 (pth 'anr 'anr 'anl 'anl 'anr))) (iand ,(from 1 (pth 'anr 'anr 'anl 'anr 'anl))
								,(mps '(!! cgc_pigeon x y z)
									`(iand (iand ,(from 1 (pth 'anr 'anl 'anr 'anl)) (Lsyl indNatCv anrl)) ,(from 1 (pth 'anr 'anl 'anl)))
									`(iand
										,(all '(x) `(exp (Lsyl (!! eximi y (iand (Lsyl cgr_relI anl) anr)) ,(mps '(!! cgr_takes w r b s d x y u m v n c f t e q p)
											(from 1 `(iand (iand (iand (iand ,(from 2 'anl) ,(from 2 (pth 'anr 'anl 'anr))) (iand ,(from 1 (pth 'anr 'anl 'anl)) ,(from 1 (pth 'anr 'anr 'anl 'anl 'anl)))) (iand ,(from 2 (pth 'anr 'anl 'anl)) ,(from 2 'anrr)))
												(iand ,(from 1 (pth 'anr 'anl 'anr 'anl)) (iand (Lsyl indNatCv anrl) anrr))))
											'anr))))
										,(all '(x y z) `(Lsyl cgr_relInj (iand ,(from 2 'anl) ,(from 2 (pth 'anr 'anl 'anr)))))))))))))))))
		(theorem F cgr_roomAt ((U L C A I F O P T E X Y S G Q N class) (bound w r b s d set))
			(str inv #" -> (cgc_obj I w r b s d /\ cgr_none F w) /\ cgc_tile w r b Q N -> ~ paLT E (pAdd G N)")
			`(exp (!! opsUseNat u (Lsyl anl (Lsyl anr (Lsyl cgi_tileNat anrr))) (!! opsUseNat m ,(from 1 '(Lsyl anr (Lsyl anr (Lsyl cgi_tileNat anrr))))
				(mpbid (noteqd (Lsyl ordLtCongR (Lsyl Taddeq2 anrr))) (Lsyl (!! cgr_room w r b s d u m g k l x y z) (iand ,(from 2 'anl) (iand ,(from 2 'anrl)
					(mpbird ,(congr 'congr_cgc_tile same same same '(Lsyl anr anlr) 'anrr) ,(from 2 'anrr))))))))))
		(theorem F pub cgc_room ((U L C A I F O P T E X Y S G Q N class) (bound n set) (v r b s d set))
			(str inv #" -> (cgc_obj I v r b s d /\ ~ E. n pr v n e. F) /\ cgc_tile v r b Q N -> ~ paLT E (pAdd G N)")
			(named (of-names `((w ,V) (c ,V) (f ,V) (t ,V) (e ,V))
				'(imp (cgc_inv U L C A I F O P T E X Y S G) (imp (and (and (cgc_obj I w c f t e) (cgr_none F w)) (cgc_tile w c f Q N)) (not (paLT E (pAdd G N)))))
				'(!! cgr_roomAt w c f t e))))))
