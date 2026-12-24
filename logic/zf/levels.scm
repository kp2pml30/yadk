(define-library (logic zf levels)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(prefix (only (logic zf pair) F) logic/zf/pair:))
	(export F)
	(begin
		(define F (unit "logic/zf/levels"))
		(import-unit F logic/zf/pair:F)
		(def F lvSub ((a b set) (dummy x set)) wff #"A. x (x es. a -> x es. b)")
		(def F lvIn ((h d x set) (dummy c set)) wff #"E. c ((c es. h /\ c es. d) /\ lvSub x c)")
		(def F lvHist ((h set) (dummy d x set)) wff #"A. d A. x (d es. h -> (x es. d <-> lvIn h d x))")
		(def F lvOf ((h x set) (dummy c set)) wff #"E. c (c es. h /\ lvSub x c)")
		(def F lvTop ((h s set) (dummy x set)) wff #"A. x (x es. s <-> lvOf h x)")
		(def F lvLevel ((s set) (dummy h set)) wff #"E. h (lvHist h /\ lvTop h s)")

		(theorem F lvBeta ((t set) (bound x y set) (p (wff x)) (q wff) (h #"x =s t -> (p <-> q)")) #"t ec. {x | p} <-> q"
			'(bitr ax_clab (bitr (ibii (!! get y (syld Lmpcom (bi1d (!! aleqd x (imeq1d eqeq2))))) (!! iald y (Lcom12 (bi2d (!! aleqd x (imeq1d eqeq2))))))
				(ibii (!! get x (syld Lmpcom (bi1d h))) (!! iald x (Lcom12 (bi2d h)))))))
		(theorem F lvMemR ((a b i set)) #"a =s b -> (i es. a <-> i es. b)" '(ibid ax_9 (Lsyl ax_9 eqcom)))
		(theorem F lvMemC ((a b set) (D class)) #"a =s b -> (a ec. D <-> b ec. D)" '(ibid ax_8b (Lsyl ax_8b eqcom)))

		(theorem F lvSubE ((a b x set) (bound y set)) #"lvSub a b -> x es. a -> x es. b" '(!! get y (bi1d (imeqd elemEq elemEq))))
		(theorem F lvSubL ((a b x set) (bound y set)) #"a =s b -> (lvSub a x <-> lvSub b x)" '(!! aleqd y (imeq1d lvMemR)))
		(theorem F lvSubSame ((a set) (bound y set)) #"lvSub a a" '(!! ax_gen y Lid))
		(theorem F lvOfEq ((h a b set) (bound c set)) #"a =s b -> (lvOf h a <-> lvOf h b)" '(!! exeqd c (aneq2d (!! lvSubL y))))
		(theorem F lvTopAt ((h s x set) (bound y set)) #"lvTop h s -> (x es. s <-> lvOf h x)" '(!! get y (bi1d (bieqd elemEq (!! lvOfEq c)))))
		(theorem F lvHistAt ((h set) (bound d x set)) #"lvHist h /\ d es. h -> (x es. d <-> lvIn h d x)" '(imp (Lsyl (!! eal x) (!! eal d))))

		# The members of a set in a class, and the least of them
		(def F local lvPart ((b a set) (D class) (dummy y set)) wff #"A. y (y es. b <-> y es. a /\ y ec. D)")
		(theorem F lvPartAt ((b a y set) (D class) (bound z set)) #"lvPart b a D -> (y es. b <-> y es. a /\ y ec. D)" '(!! get z (bi1d (bieqd elemEq (aneqd elemEq lvMemC)))))
		(theorem F lvPartSome ((a set) (D class) (bound b y set)) #"E. b lvPart b a D" '(!! separate b y))
		(def F local lvNo ((D class) (dummy x set)) class #"{x | ~ x ec. D}")
		(theorem F lvNoAt ((D class) (y set) (bound x z set)) #"y ec. lvNo D <-> ~ y ec. D" '(!! lvBeta x z (noteqd lvMemC)))
		(def F local lvHas ((a set) (D class) (dummy y set)) wff #"E. y (y es. a /\ y ec. D)")
		(def F local lvBelow ((a y set) (D class) (dummy u set)) wff #"A. u (u es. a /\ u es. y -> u ec. D)")
		(def F local lvInd ((a set) (D class) (dummy y set)) wff #"A. y (y es. a /\ lvBelow a y D -> y ec. D)")
		(def F local lvLow ((y a set) (D class) (dummy u set)) wff #"A. u (u es. y -> ~(u es. a /\ u ec. D))")
		(def F local lvLeastIn ((a set) (D class) (dummy y set)) wff #"E. y ((y es. a /\ y ec. D) /\ lvLow y a D)")
		(theorem F lvLeastOne ((a set) (D class) (bound y u b set))
			#"lvHas a D -> lvLeastIn a D"
			(named (uses '(b) '(La1i (!! lvPartSome b y))
				(uses '(y) `(Lsyl (!! ax_reg y u) (Lmpd ,(up 1) (!! eximd y (Lsyl Lbi2 (Lsyl lvPartAt anr)))))
					`(Lsyl (!! iex y) (iand (mpbid (Lsyl lvPartAt ,(at 2 1)) ,(fst (at 2 2)))
						(!! iald v (exp (Lmpd ,(by `(Lsyl (!! get u (bi1d (imeqd elemEq (noteqd elemEq)))) ,(snd (at 3 2))) 'anr) (con3d (Lsyl Lbi2 (Lsyl lvPartAt ,(at 3 1)))))))))))))
		(theorem F lvIndNone ((a set) (D class) (bound y u b set)) #"lvInd a D -> ~ lvHas a (lvNo D)"
			`(inotda ,(uses '(y) '(Lsyl (!! lvLeastOne y u b) anr)
				`(sylc absurd (Lsyl (bi1i (!! lvNoAt x z)) ,(snd (fst (at 1 1))))
					,(by (all 'y (fst (up 1))) `(iand ,(fst (fst (at 1 1))) (!! iald u (exp (casesd (exp anr)
						(exp (sylc absurd ,(by (all 'u (snd (at 3 1))) (snd (at 3 2))) (iand ,(fst (at 3 2)) (Lsyl (bi2i (!! lvNoAt x z)) anr)))))))))))))
		(theorem F lvIndAll ((a set) (D class) (bound y u set)) #"lvInd a D -> A. y (y es. a -> y ec. D)"
			(named `(!! iald y (exp (casesd (exp anr)
				(exp (sylc absurd (Lsyl (!! lvIndNone y u b) ,(up 2)) (Lsyl (!! iex y) (iand ,(at 2 1) (Lsyl (bi2i (!! lvNoAt x z)) anr))))))))))

		(theorem F pub setInduction ((a set) (D class) (bound y u set)) #"A. y (y es. a /\ A. u (u es. a /\ u es. y -> u ec. D) -> y ec. D) -> A. y (y es. a -> y ec. D)"
			'(!! lvIndAll y u))

		# The members of a history are transitive, and levels
		(def F local lvTr ((y set) (dummy z set)) wff #"A. z (z es. y -> lvSub z y)")
		(def F local lvTrs ((dummy y set)) class #"{y | lvTr y}")
		(theorem F lvTrsAt ((y set) (bound x v z w set)) #"y ec. lvTrs <-> lvTr y"
			'(!! lvBeta x v (!! aleqd z (imeqd lvMemR (!! aleqd w (imeq2d lvMemR))))))
		(theorem F lvTrAt ((x y set) (bound z w set)) #"lvTr y /\ x es. y -> lvSub x y" '(imp (!! get z (bi1d (imeqd elemEq (!! lvSubL w))))))
		(theorem F lvHistStep ((h set) (bound d set)) #"lvHist h /\ (d es. h /\ lvBelow h d lvTrs) -> d ec. lvTrs"
			(named `(Lsyl (bi2i (!! lvTrsAt x1 v1 z1 w1)) (!! iald z (exp (!! iald x (exp
				,(uses '(u) `(mpbid (Lsyl (!! lvHistAt d z) (iand ,(fst (up 2)) ,(fst (snd (up 2))))) ,(at 2 1))
					`(mpbird (Lsyl (!! lvHistAt d x) (iand ,(fst (up 3)) ,(fst (snd (up 3))))) (Lsyl (!! iex u) (iand ,(fst (at 3 3))
						(Lsyl (!! lvTrAt z1 w1) (iand (Lsyl (bi1i (!! lvTrsAt x1 v1 z1 w1)) ,(by (all 'u (snd (snd (up 3)))) (fst (at 3 3)))) ,(by `(Lsyl (!! lvSubE y1) ,(snd (at 3 3))) (at 3 2)))))))))))))))
		(theorem F lvHistTrs ((h set) (bound d set)) #"lvHist h -> A. d (d es. h -> d ec. lvTrs)"
			(named '(Lsyl (!! lvIndAll d u) (!! iald d (exp (!! lvHistStep d))))))
		(theorem F lvHistTr ((h set) (bound d set)) #"lvHist h /\ d es. h -> lvTr d"
			(named `(Lsyl (bi1i (!! lvTrsAt x1 v1 z1 w1)) ,(by (all 'd '(Lsyl (!! lvHistTrs d) anl)) 'anr))))
		(theorem F lvMemSelf ((i a set) (bound x y set)) #"i ec. a <-> i es. a" '(!! lvBeta x y elemEq))
		(theorem F lvHistLevel ((h set) (bound d set)) #"lvHist h /\ d es. h -> lvLevel d"
			(named (uses '(k) '(La1i (!! lvPartSome k y))
				(let ((in-k (λ (d p q) `(mpbird (Lsyl (!! lvPartAt z) ,(at d 1)) (iand ,p (Lsyl (bi2i (!! lvMemSelf x1 y1)) ,q))))) (out-k (λ (d p) `(mpbid (Lsyl (!! lvPartAt z) ,(at d 1)) ,p))))
					`(Lsyl (!! iex k) (iand
						(!! iald e (!! iald x (exp
							(bitrd (Lsyl (!! lvHistAt e x) (iand ,(fst (up 2)) ,(fst (out-k 2 'anr)))) (ibid
								,`(exp ,(uses '(c) 'anr
									`(Lsyl (!! iex c) (iand (iand ,(in-k 4 (fst (fst 'anr)) (by `(Lsyl (!! lvSubE y1) (Lsyl (!! lvTrAt z1 w1) (iand (Lsyl (!! lvHistTr d) ,(up 4)) (Lsyl (bi1i (!! lvMemSelf x1 y1)) ,(snd (out-k 4 (at 4 2))))))) (snd (fst 'anr))))
										,(snd (fst 'anr))) ,(snd 'anr)))))
								,`(exp ,(uses '(c) 'anr `(Lsyl (!! iex c) (iand (iand ,(fst (out-k 4 (fst (fst 'anr)))) ,(snd (fst 'anr))) ,(snd 'anr))))))))))
						(!! iald x (bitrd (Lsyl (!! lvHistAt d x) ,(up 1)) (ibid
							,`(exp ,(uses '(c) 'anr `(Lsyl (!! iex c) (iand ,(in-k 3 (fst (fst 'anr)) (snd (fst 'anr))) ,(snd 'anr)))))
							,`(exp ,(uses '(c) 'anr `(Lsyl (!! iex c) (iand (iand ,(fst (out-k 3 (fst 'anr))) (Lsyl (bi1i (!! lvMemSelf x1 y1)) ,(snd (out-k 3 (fst 'anr))))) ,(snd 'anr))))))))))))))
		(theorem F lvOfSelf ((h c set) (bound x y set)) #"c es. h -> lvOf h c" '(!! put x (exp (iand (imp memberFlip) (!! iald y (Lsyl ax_9 (Lsyl eqcom anl)))))))

		# So a level is described without its history
		(theorem F pub levelSub ((s x y set)) #"lvLevel s -> lvSub x y -> y es. s -> x es. s"
			(named `(exp (exp ,(uses '(h) '(Lsyl anl anl)
				(uses '(c) `(mpbid (Lsyl (!! lvTopAt z) ,(snd 'anr)) ,(snd (up 1)))
					`(mpbird (Lsyl (!! lvTopAt z) ,(snd (at 2 1))) (Lsyl (!! iex c) (iand ,(fst 'anr)
						(!! iald x1 (exp ,(by `(Lsyl (!! lvSubE y1) ,(snd (at 3 2))) (by `(Lsyl (!! lvSubE y1) ,(snd (fst (up 3)))) 'anr)))))))))))))
		(theorem F pub levelTrans ((s x y set)) #"lvLevel s -> y es. s -> x es. y -> x es. s"
			(named `(exp (exp ,(uses '(h) '(Lsyl anl anl)
				(uses '(c) `(mpbid (Lsyl (!! lvTopAt z) ,(snd 'anr)) ,(snd (fst (up 1))))
					`(mpbird (Lsyl (!! lvTopAt z) ,(snd (at 2 1))) (Lsyl (!! iex c) (iand ,(fst 'anr)
						(Lsyl (!! lvTrAt z1 w1) (iand (Lsyl (!! lvHistTr c) (iand ,(fst (at 2 1)) ,(fst 'anr))) ,(by `(Lsyl (!! lvSubE y1) ,(snd 'anr)) (snd (up 2))))))))))))))
		(def F local lvCov ((s x set) (dummy r set)) wff #"E. r ((r es. s /\ lvLevel r) /\ lvSub x r)")
		(theorem F lvCoverOf ((s x set)) #"lvLevel s -> x es. s -> lvCov s x"
			(named `(exp ,(uses '(h) 'anl
				(uses '(r) `(mpbid (Lsyl (!! lvTopAt z) ,(snd 'anr)) ,(snd (up 1)))
					`(Lsyl (!! iex r) (iand (iand (mpbird (Lsyl (!! lvTopAt z) ,(snd (at 2 1))) (Lsyl (!! lvOfSelf x1 y1) ,(fst 'anr)))
						(Lsyl (!! lvHistLevel r) (iand ,(fst (at 2 1)) ,(fst 'anr)))) ,(snd 'anr))))))))
		(theorem F pub levelCover ((s x set) (bound r set)) #"lvLevel s -> x es. s -> E. r ((r es. s /\ lvLevel r) /\ lvSub x r)" 'lvCoverOf)
		(theorem F lvLevelC ((a b set) (bound h x set)) #"a =s b -> (lvLevel a <-> lvLevel b)" '(!! exeqd h (aneq2d (!! aleqd x (bieq1d lvMemR)))))

		# Least levels
		(def F lvMin ((D class) (t set) (dummy u set)) wff #"(lvLevel t /\ t ec. D) /\ A. u (u es. t -> lvLevel u -> ~u ec. D)")
		(theorem F lvMinC ((D class) (a b set) (bound u h x set)) #"a =s b -> (lvMin D a <-> lvMin D b)"
			'(aneqd (aneqd (!! lvLevelC h x) lvMemC) (!! aleqd u (imeq1d lvMemR))))
		(theorem F lvMinAt ((D class) (t v set) (bound u h x set)) #"(lvMin D t /\ v es. t) /\ lvLevel v -> ~ v ec. D"
			(by (by '(Lsyl (!! get u (bi1d (imeqd elemEq (imeqd (!! lvLevelC h x) (noteqd lvMemC))))) (Lsyl anr (Lsyl anl anl))) (snd 'anl)) 'anr))
		(def F local lvOk ((D class) (dummy t set)) class #"{t | lvLevel t /\ t ec. D}")
		(theorem F lvOkAt ((D class) (t set) (bound x y h z set)) #"t ec. lvOk D <-> lvLevel t /\ t ec. D" '(!! lvBeta x y (aneqd (!! lvLevelC h z) lvMemC)))
		(def F local lvSome ((D class) (dummy t set)) wff #"E. t lvMin D t")
		(theorem F lvLeastOf ((D class) (s set)) #"lvLevel s /\ s ec. D -> lvSome D"
			(named (let ((ok '(!! lvOkAt x1 y1 h1 z1)))
				`(casesd
					(exp ,(uses '(t) '(Lsyl (!! lvLeastOne t u b) anr)
						`(Lsyl (!! iex t) (iand (Lsyl (bi1i ,ok) ,(snd (fst 'anr)))
							(!! iald u (exp (exp (inotda (sylc absurd ,(by (all 'u (snd (at 4 1))) (at 4 2))
								(iand (Lmpd ,(at 4 2) (Lmpd ,(fst (fst (at 4 1))) (Lsyl levelTrans ,(fst (fst (up 4)))))) (Lsyl (bi2i ,ok) (iand ,(at 4 3) ,(at 4 4)))))))))))))
					(exp (!! put t (exp (mpbird (Lsyl (!! lvMinC u h x) anl) (iand ,(fst 'anr) (!! iald u (exp (exp (inotda
						(sylc absurd ,(snd (snd (up 3))) (Lsyl (!! iex u) (iand ,(at 3 1) (Lsyl (bi2i ,ok) (iand ,(at 3 2) ,(at 3 3)))))))))))))))))))
		(theorem F pub levelLeast ((D class) (s set) (bound t set)) #"lvLevel s /\ s ec. D -> E. t lvMin D t" 'lvLeastOf)

		# Levels are ordered by membership
		(def F local lvCmp ((s t set)) wff #"(s es. t \/ s =s t) \/ t es. s")
		(def F local lvOff ((s set) (dummy t set)) class #"{t | lvLevel t /\ ~ lvCmp s t}")
		(def F local lvBad ((dummy s set)) class #"{s | lvLevel s /\ lvSome (lvOff s)}")
		(theorem F lvOr ((G a b c d wff) (h #"G -> (a <-> b)") (k #"G -> (c <-> d)")) #"G -> (a \/ c <-> b \/ d)" '(bitrd (oreq1d h) (oreq2d k)))
		(theorem F lvCmpL ((a b t set)) #"a =s b -> (lvCmp a t <-> lvCmp b t)" '(lvOr (lvOr elemEq eqeq1) lvMemR))
		(theorem F lvCmpR ((a b s set)) #"a =s b -> (lvCmp s a <-> lvCmp s b)" '(lvOr (lvOr lvMemR eqeq2) elemEq))
		(theorem F lvOffAt ((s t set) (bound x y h z set)) #"t ec. lvOff s <-> lvLevel t /\ ~ lvCmp s t" '(!! lvBeta x y (aneqd (!! lvLevelC h z) (noteqd lvCmpR))))
		(theorem F lvOffC ((a b set) (bound t x set)) #"a =s b -> lvOff a = lvOff b" '(!! iald t (bitrd (La1i (!! lvOffAt x1 y1 h1 z1)) (bitr4d (aneq2d (noteqd lvCmpL)) (La1i (!! lvOffAt x1 y1 h1 z1))))))
		(def F local lvNone ((D class) (t set) (dummy u set)) wff #"A. u (u es. t -> lvLevel u -> ~u ec. D)")
		(theorem F lvBadAt ((s set) (bound x y t u h z set)) #"s ec. lvBad <-> lvLevel s /\ lvSome (lvOff s)"
			'(!! lvBeta x y (aneqd (!! lvLevelC h z) (!! exeqd t (aneqd (aneq2d (Lsyl (!! eal t) (!! lvOffC t h))) (!! aleqd u (imeq2d (imeq2d (noteqd (Lsyl (!! eal u) (!! lvOffC u h)))))))))))
		(theorem F lvNoOff ((s t set)) #"(lvLevel s /\ ~ s ec. lvBad) /\ lvLevel t -> lvCmp s t"
			(named `(casesd (exp anr) (exp (sylc absurd ,(snd (fst (up 1))) (Lsyl (bi2i (!! lvBadAt x1 y1 t1 u1 h1 z1)) (iand ,(fst (fst (up 1)))
				(Lsyl lvLeastOf (iand ,(snd (up 1)) (Lsyl (bi2i (!! lvOffAt x1 y1 h1 z1)) (iand ,(snd (up 1)) anr)))))))))))
		(theorem F lvOffNo ((s t set)) #"lvLevel t /\ ~ t ec. lvOff s -> lvCmp s t"
			(named `(casesd (exp anr) (exp (sylc absurd ,(snd (up 1)) (Lsyl (bi2i (!! lvOffAt x1 y1 h1 z1)) (iand ,(fst (up 1)) anr)))))))
		# the least level s that some is not comparable to, and the least such t, have the same members
		(define cmp-s (snd '(Lsyl (bi1i (!! lvOffAt x1 y1 h1 z1)) (Lsyl anr (Lsyl anl anr)))))
		(define SAME "(lvMin lvBad s /\\ lvMin (lvOff s) t) /\\ ~ lvCmp s t")
		(define lev-s '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
		(define lev-t '(Lsyl anl (Lsyl anl (Lsyl anr anl))))
		(define (deep p d) `(Lsyl ,p ,(up d)))
		(theorem F lvSameL ((s t x set)) (string-append SAME " -> x es. s -> x es. t")
			(named `(exp ,(uses '(r) `(Lmpd anr (Lsyl levelCover ,(deep lev-s 1)))
				(let ((no (λ (d p) `(sylc absurd ,(snd (up d)) ,p))) (r-in (fst (fst (at 3 2)))))
					(split `(Lsyl lvNoOff (iand (iand ,(snd (fst (at 2 2))) (Lsyl (!! lvMinAt u1 h1 x1) (iand (iand ,(fst (fst (up 2))) ,(fst (fst (at 2 2)))) ,(snd (fst (at 2 2)))))) ,(deep lev-t 2)))
						(split 'anr
							(by (by `(Lsyl levelSub ,(deep lev-t 4)) (snd (at 4 2))) 'anr)
							(no 4 `(orrd (mpbid (Lsyl elemEq anr) ,(fst (fst (at 4 2)))))))
						(no 3 `(orrd ,(by (by `(Lsyl levelTrans ,(deep lev-s 3)) r-in) 'anr)))))))))
		(theorem F lvSameR ((s t x set)) (string-append SAME " -> x es. t -> x es. s")
			(named `(exp ,(uses '(r) `(Lmpd anr (Lsyl levelCover ,(deep lev-t 1)))
				(let ((no (λ (d p) `(sylc absurd ,(snd (up d)) ,p))) (r-in (λ (d) (fst (fst (at d 2))))))
					(split `(Lsyl lvOffNo (iand ,(snd (fst (at 2 2))) (Lsyl (!! lvMinAt u1 h1 x1) (iand (iand ,(snd (fst (up 2))) ,(fst (fst (at 2 2)))) ,(snd (fst (at 2 2)))))))
						(split 'anr
							(no 4 `(orld (orld ,(by (by `(Lsyl levelTrans ,(deep lev-t 4)) (r-in 4)) 'anr))))
							(no 4 `(orld (orld (mpbird (Lsyl elemEq anr) ,(r-in 4))))))
						(by (by `(Lsyl levelSub ,(deep lev-s 3)) (snd (at 3 2))) 'anr)))))))
		(theorem F lvSameNo ((s t set)) #"lvMin lvBad s /\ lvMin (lvOff s) t -> lvCmp s t"
			(named `(casesd (exp anr) (exp (orld (orrd (Lsyl (!! ax_ext x) (!! iald x (ibid lvSameL lvSameR)))))))))
		(theorem F lvMinD ((D class) (t set)) #"lvMin D t -> t ec. D" (named (snd 'anl)))
		(theorem F lvNoBadAt ((bound s set)) #"lvMin lvBad s -> ~ lvSome lvBad"
			(named (uses '(t) (snd `(Lsyl (bi1i (!! lvBadAt x1 y1 t1 u1 h1 z1)) lvMinD))
				`(sylc absurd ,(snd `(Lsyl (bi1i (!! lvOffAt x1 y1 h1 z1)) (Lsyl lvMinD anr))) (Lsyl lvSameNo Lid)))))
		(theorem F lvSomeNo () #"lvSome lvBad -> ~ lvSome lvBad" (named '(!! eex s (!! lvNoBadAt s))))
		(theorem F lvNoBad () #"~ lvSome lvBad" '(ax_mp lvSomeNo inot))
		(theorem F pub levelCompare ((s t set)) #"lvLevel s /\ lvLevel t -> (s es. t \/ s =s t) \/ t es. s"
			(named `(Lsyl lvNoOff (iand (iand anl (inotda (sylc absurd (La1i lvNoBad) (Lsyl lvLeastOf (iand ,(fst 'anl) anr))))) anr))))
		(theorem F lvMinOneL ((D class) (s t set)) #"lvMin D s /\ lvMin D t -> s es. t -> s =s t"
			(named `(exp (sylc absurd (Lsyl (!! lvMinAt u1 h1 x1) (iand (iand ,(snd 'anl) anr) ,(fst (fst (fst 'anl))))) (Lsyl lvMinD ,(fst 'anl))))))
		(theorem F pub levelMinOne ((D class) (s t set)) #"lvMin D s /\ lvMin D t -> s =s t"
			(named (split `(Lsyl levelCompare (iand ,(fst (fst 'anl)) ,(fst (fst 'anr))))
				(split 'anr (by '(Lsyl lvMinOneL anll) 'anr) 'anr)
				`(Lsyl eqcom ,(by `(Lsyl lvMinOneL (iand ,(snd 'anl) ,(fst 'anl))) 'anr)))))

		# Above the levels of a set is another
		(def F local lvInU ((y h set) (dummy z set)) wff #"E. z (y es. z /\ z es. h)")
		(def F local lvUn ((m h set) (dummy y set)) wff #"A. y (lvInU y h -> y es. m)")
		(def F local lvPow ((q m set) (dummy y z set)) wff #"A. y (A. z (z es. y -> z es. m) -> y es. q)")
		(theorem F lvInUC ((a b h set) (bound z set)) #"a =s b -> (lvInU a h <-> lvInU b h)" '(!! exeqd z (aneq1d elemEq)))
		(theorem F lvInUI ((a b h set) (bound z set)) #"a es. b /\ b es. h -> lvInU a h"
			`(!! put z (exp (iand (mpbird (Lsyl lvMemR anl) ,(fst 'anr)) (mpbird (Lsyl elemEq anl) ,(snd 'anr))))))
		(theorem F lvUnIn ((m h a b set) (bound y z set)) #"lvUn m h -> a es. b /\ b es. h -> a es. m"
			'(syl5 (!! lvInUI z) (!! get y (bi1d (imeqd (!! lvInUC z) elemEq)))))
		(theorem F lvPowIn ((q m a set) (bound y z set)) #"lvPow q m -> lvSub a m -> a es. q"
			'(!! get y (bi1d (imeqd (!! aleqd z (imeq1d lvMemR)) elemEq))))
		(theorem F lvTopSome ((h set) (bound s x set)) #"T. -> E. s lvTop h s"
			(named (uses '(m) '(La1i (!! ax_un m y z))
				(uses '(q) '(La1i (!! ax_pow q y z))
					`(Lmpd (La1i (! separate q s x (lvOf h x)))
						(!! eximd s (!! alimd x (exp (bitrd anr (ibid (La1i anr) (exp (iand
							,(by `(Lsyl (!! lvPowIn y1 z1) ,(at 4 2)) `(!! iald x1 (exp
								,(uses '(c) '(Lsyl anr anl) (by `(Lsyl (!! lvUnIn y1 z1) ,(at 6 1)) `(iand ,(by `(Lsyl (!! lvSubE y1) ,(snd (at 6 6))) (at 6 5)) ,(fst (at 6 6))))))))
							anr))))))))))))
		(def F local lvInto ((a r set) (dummy k set)) wff #"E. k ((k es. a /\ lvLevel k) /\ r es. k)")
		(def F local lvUnder ((a set) (dummy r set)) class #"{r | lvLevel r /\ (r es. a \/ lvInto a r)}")
		(theorem F lvUnderAt ((a r set) (bound x y h z k set)) #"r ec. lvUnder a <-> lvLevel r /\ (r es. a \/ lvInto a r)"
			'(!! lvBeta x y (aneqd (!! lvLevelC h z) (lvOr elemEq (!! exeqd k (aneq2d elemEq))))))
		(def F local lvIs ((h set) (D class) (dummy r set)) wff #"A. r (r es. h <-> r ec. D)")
		(theorem F lvIsAt ((h r set) (D class) (bound x set)) #"lvIs h D -> (r es. h <-> r ec. D)" '(!! get x (bi1d (bieqd elemEq lvMemC))))
		(theorem F lvPairL ((a b p set) (bound z set)) #"upair a b p -> a es. p" '(!! get z (exp (mpbid (Lsyl elemEq anl) (mpbird anr (orld anl))))))
		(theorem F lvPairR ((a b p set) (bound z set)) #"upair a b p -> b es. p" '(!! get z (exp (mpbid (Lsyl elemEq anl) (mpbird anr (orrd anl))))))
		(def F local lvFrom ((a v p w h set)) wff #"((lvUn v a /\ upair a v p) /\ lvUn w p) /\ lvPart h w (lvUnder a)")
		(theorem F lvUnderIn ((a v p w h r set)) #"lvFrom a v p w h -> r ec. lvUnder a -> r es. w"
			(named `(exp ,(split (snd '(Lsyl (bi1i (!! lvUnderAt x1 y1 h1 z1 k)) anr))
				(by `(Lsyl (!! lvUnIn y1 z1) ,(snd (fst (up 2)))) `(iand anr (Lsyl (!! lvPairL z1) ,(snd (fst (fst (up 2)))))))
				(uses '(k) 'anr
					(by `(Lsyl (!! lvUnIn y1 z1) ,(snd (fst (up 3)))) `(iand
						,(by `(Lsyl (!! lvUnIn y1 z1) ,(fst (fst (fst (up 3))))) `(iand ,(snd 'anr) ,(fst (fst 'anr))))
						(Lsyl (!! lvPairR z1) ,(snd (fst (fst (up 3))))))))))))
		(theorem F lvUnderIs ((a v p w h set)) #"lvFrom a v p w h -> lvIs h (lvUnder a)"
			(named '(!! iald r (bitrd (Lsyl (!! lvPartAt z) anr) (ibid (La1i anr) (exp (iand (imp lvUnderIn) anr)))))))
		(def F local lvUSet ((a set) (dummy h set)) wff #"E. h lvIs h (lvUnder a)")
		(theorem F lvUnderSet ((a set)) #"T. -> lvUSet a"
			(named (uses '(v) '(La1i (!! ax_un v y z))
				(uses '(p) '(La1i (!! pairExists p))
					(uses '(w) '(La1i (!! ax_un w y z))
						(uses '(h) '(La1i (!! lvPartSome h y))
							`(Lsyl (!! iex h) (Lsyl lvUnderIs (iand (iand (iand ,(at 4 1) ,(at 4 2)) ,(at 4 3)) ,(at 4 4))))))))))
		(define under '(!! lvUnderAt x1 y1 h1 z1 k))
		(theorem F lvUnderDown ((a d r set)) #"(d ec. lvUnder a /\ r es. d) /\ lvLevel r -> r ec. lvUnder a"
			(named `(Lsyl (bi2i ,under) (iand anr (orrd ,(split (snd `(Lsyl (bi1i ,under) ,(fst 'anl)))
				`(!! put k (exp (iand (iand (mpbird (Lsyl elemEq anl) ,(snd 'anr)) (mpbird (Lsyl (!! lvLevelC h1 z1) anl) ,(fst `(Lsyl (bi1i ,under) ,(fst (fst (fst 'anr))))))) (mpbird (Lsyl lvMemR anl) ,(snd (fst (fst 'anr)))))))
				(uses '(k) 'anr `(Lsyl (!! iex k) (iand ,(fst 'anr) ,(by (by `(Lsyl levelTrans ,(snd (fst 'anr))) (snd 'anr)) (snd (fst (up 2)))))))))))))
		(theorem F lvUnderHist ((a h set)) #"lvIs h (lvUnder a) -> lvHist h"
			(named (let ((in (λ (d) `(Lsyl (!! lvIsAt z2) ,(up d)))))
				`(!! iald d (!! iald x (exp (ibid
					(exp ,(uses '(c) `(Lmpd anr (Lsyl levelCover ,(fst `(Lsyl (bi1i ,under) (mpbid ,(in 2) ,(at 2 1))))))
						`(Lsyl (!! iex c) (iand (iand (mpbird ,(in 3) (Lsyl lvUnderDown (iand (iand (mpbid ,(in 3) ,(at 3 1)) ,(fst (fst 'anr))) ,(snd (fst 'anr))))) ,(fst (fst 'anr))) ,(snd 'anr)))))
					(exp ,(uses '(c) 'anr
						(by (by `(Lsyl levelSub ,(fst `(Lsyl (bi1i ,under) (mpbid ,(in 3) ,(at 3 1))))) (snd 'anr)) (snd (fst 'anr))))))))))))
		(def F local lvAbove ((a set) (dummy s r set)) wff #"E. s (lvLevel s /\ A. r (r es. a /\ lvLevel r -> r es. s))")
		(theorem F lvAboveOf ((a set)) #"lvAbove a"
			(named `(ax_mp tru ,(uses '(h) 'lvUnderSet
				(uses '(s) '(La1i (ax_mp tru (!! lvTopSome s x)))
					`(Lsyl (!! iex s) (iand
						(Lsyl (!! iex h) (iand (Lsyl lvUnderHist ,(at 2 1)) anr))
						(!! iald r (exp (mpbird (Lsyl (!! lvTopAt z) ,(at 3 2)) (Lsyl (!! lvOfSelf x1 y1) (mpbird (Lsyl (!! lvIsAt z2) ,(at 3 1))
							(Lsyl (bi2i ,under) (iand ,(snd 'anr) (orld ,(fst 'anr))))))))))))))))

		(theorem F pub levelAbove ((a set) (bound s r set)) #"E. s (lvLevel s /\ A. r (r es. a /\ lvLevel r -> r es. s))" 'lvAboveOf)

		# Replacement by the least levels
		(def F local lvUnit ((D class) (dummy x z set)) wff #"E. x A. z (lvMin D z -> z =s x)")
		(theorem F lvOneSome ((D class)) #"lvSome D -> lvUnit D" (named '(!! eex x (Lsyl (!! iex x) (!! iald z (exp (Lsyl levelMinOne (iand anr anl))))))))
		(theorem F lvOneNone ((D class)) #"~ lvSome D -> lvUnit D" (named '(Lsyl (!! iex x) (!! iald z (exp (sylc absurd anl (Lsyl (!! iex z) anr)))))))
		(theorem F lvOneOf ((D class)) #"lvUnit D" '(cases lvOneSome lvOneNone))
		(theorem F lvExIm ((bound y set) (p (wff y)) (q wff)) #"(E. y p -> q) -> A. y (p -> q)"
			'(casesd (exp (Lsyl (!! iald y ax_1) (Lmpd anr anl))) (La1i (Lsyl (!! alimi y absurd) (bi2i alnex)))))
		(def F local lvReach ((b s set) (dummy t set)) wff #"A. t (t es. b /\ lvLevel t -> t es. s)")
		(def F local lvSent ((a b y set) (D class) (dummy t set)) wff #"A. t (y es. a /\ lvMin D t -> t es. b)")
		(def F local lvSomeL ((D class) (dummy t set)) wff #"E. t (lvLevel t /\ t ec. D)")
		(theorem F lvChooseIn ((a b s y set) (D class) (bound t set))
			#"lvReach b s /\ ((y es. a -> lvSomeL D) /\ lvSent a b y D) -> y es. a -> E. t (t es. s /\ lvMin D t)"
			(named `(exp (Lmpd (Lmpd (Lmpd anr ,(fst (snd 'anl))) (La1i (!! eex t lvLeastOf)))
				(!! eximd t (exp (iand ,(by (all 't (fst (up 2))) `(iand ,(by (all 't (snd (snd (up 2)))) '(iand (Lsyl anr anl) anr)) ,(fst (fst 'anr)))) anr)))))))
		(theorem F lvChooseAt ((a b s set) (bound y t set) (D (class y)))
			#"lvLevel s /\ A. t (t es. b /\ lvLevel t -> t es. s) -> (y es. a -> E. t (lvLevel t /\ t ec. D)) /\ A. t (y es. a /\ lvMin D t -> t es. b) -> (y es. a -> E. t (t es. s /\ lvMin D t))"
			'(exp (Lsyl (!! lvChooseIn t) (iand (Lsyl anr anl) anr))))
		(theorem F pub levelChoose ((a set) (bound y t s set) (D (class y)))
			#"A. y (y es. a -> E. t (lvLevel t /\ t ec. D)) -> E. s (lvLevel s /\ A. y (y es. a -> E. t (t es. s /\ lvMin D t)))"
			(named (uses '(b) '(La1i (!! ax_rep b y t (!! ax_gen y lvOneOf)))
				`(Lmpd (La1i (!! levelAbove s t))
					(!! eximd s (exp (iand ,(fst 'anr) (Lmpd (Lsyl (bi2i (!! alan y)) (iand ,(up 2) (Lsyl alcom (Lsyl (!! alimi t (Lsyl (!! lvExIm y) Lbi2)) ,(at 2 1)))))
						(Lsyl (!! alimd y (!! lvChooseAt y t)) anr)))))))))
))
