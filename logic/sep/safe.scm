(define-library (logic sep safe)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf gather)
		(logic zf context)
		(prefix (only (logic nat equations) F) logic/nat/equations:)
		(prefix (only (logic nat peano binders binders) F) logic/nat/peano/binders/binders:)
		(prefix (only (logic nat numeral bridge) F) logic/nat/numeral/bridge:))
	(export F)
	(begin
		(define F (unit "logic/sep/safe"))
		(import-unit F logic/nat/equations:F)
		(import-unit F logic/nat/peano/binders/binders:F)
		(import-unit F logic/nat/numeral/bridge:F)
		(tactic F gather gather)
		(def F sp_back ((R class) (dummy a b set)) class #"relationClass a b (iterEdge b a R)")
		(def F sp_safe ((R U class) (n s set) (dummy k t set)) wff
			#"A. k A. t (k es. n /\ t ec. U -> ~ foldVal t (sp_back R) k s)")
		(theorem F sp_backAt ((R class) (a b set)) #"iterEdge a b (sp_back R) <-> iterEdge b a R"
			(named '(!! relationAt u1 u2 (exp (bitrd (Lsyl edgeL anr) (Lsyl edgeR anl))))))
		(theorem F sp_noEl ((a h set)) #"zEmpty h -> ~a es. h" 'emptyNo)
		(theorem F pub sp_safeNone ((R U class) (n s set)) #"zEmpty n -> sp_safe R U n s"
			(named '(!! iald k (!! iald t (syl5 anl (Lsyl absurd sp_noEl))))))
		# Numbers are transitive, and their members are numbers
		(def F local sp_tr ((n set) (dummy i j set)) wff #"finiteNat n /\ A. i (i es. n -> finiteNat i /\ A. j (j es. i -> j es. n))")
		(theorem F sp_flipE ((a b c set)) #"a =s b -> (c es. a <-> c es. b)" '(ibid ax_9 (Lsyl ax_9 eqcom)))
		(theorem F sp_trEq ((a b set)) #"a =s b -> (sp_tr a <-> sp_tr b)"
			(named '(aneqd bFin (!! aleqd i (imeqd sp_flipE (aneq2d (!! aleqd j (imeq2d sp_flipE))))))))
		(theorem F sp_trAt ((a set) (bound n set)) #"a ec. {n | sp_tr n} <-> sp_tr a" '(!! mBeta n sp_trEq))
		(theorem F sp_trZero ((bound z set)) #"zEmpty z -> sp_tr z" (named '(iand finiteZero (!! iald i (Lsyl absurd sp_noEl)))))
		(def F local sp_ti ((n i set) (dummy j set)) wff #"finiteNat i /\ A. j (j es. i -> j es. n)")
		(theorem F sp_tiAt ((n set) (bound i set)) #"sp_tr n -> i es. n -> sp_ti n i" (named '(Lsyl (!! eal i) anr)))
		(theorem F sp_tiIn ((n i set) (bound j set)) #"sp_ti n i -> j es. i -> j es. n" '(Lsyl (!! eal j) anr))
		(theorem F sp_tiFin ((n i set)) #"sp_ti n i -> finiteNat i" (named 'anl))
		(theorem F sp_tiI ((G wff) (n i set) (bound j set) (ha #"G -> finiteNat i") (hb #"G -> j es. i -> j es. n")) #"G -> sp_ti n i"
			'(iand ha (!! iald j hb)))
		(theorem F sp_trI ((G wff) (n set) (bound i set) (ha #"G -> finiteNat n") (hb #"G -> i es. n -> sp_ti n i")) #"G -> sp_tr n"
			(named '(iand ha (!! iald i hb))))
		(theorem F sp_trFin ((n set)) #"sp_tr n -> finiteNat n" (named 'anl))
		(theorem F sp_trStep ((bound a b set)) #"sp_tr a /\ zSucc a b -> sp_tr b"
			(proof
				(ab #"sp_tr a /\ zSucc a b -> j1 es. a -> j1 es. b" (syl5 orl (bi2d (Lsyl succMember anr))))
				(at #"(sp_tr a /\ zSucc a b) /\ i1 es. a -> sp_ti a i1" (sylc (!! sp_tiAt i1) anll anr))
				(old #"(sp_tr a /\ zSucc a b) /\ i1 es. a -> sp_ti b i1"
					(!! sp_tiI j1 (Lsyl sp_tiFin at) (syld (Lsyl (!! sp_tiIn j1) at) (Lsyl ab anl))))
				(new #"(sp_tr a /\ zSucc a b) /\ i1 =s a -> sp_ti b i1"
					(!! sp_tiI j1 (mpbird (Lsyl bFin anr) (Lsyl sp_trFin anll)) (syld (bi1d (Lsyl sp_flipE anr)) (Lsyl ab anl))))
				(!! sp_trI i1 (sylc finiteStep (Lsyl sp_trFin anl) anr) (syld (bi1d (Lsyl succMember anr)) (eord (exp old) (exp new))))))
		(theorem F sp_trAll ((bound n set)) #"finiteNat n -> sp_tr n"
			(named '(Lsyl (bi1i (!! sp_trAt u)) (finiteInduction (iani
				(!! ax_gen z (Lsyl (bi2i (!! sp_trAt u)) (!! sp_trZero z)))
				(!! ax_gen a (!! ax_gen b (exp (Lsyl (bi2i (!! sp_trAt u)) (Lsyl (!! sp_trStep a b) (iand (Lsyl (bi1i (!! sp_trAt u)) anl) anr)))))))))))
		(theorem F sp_safeAt ((R U class) (n s set) (bound k t set)) #"sp_safe R U n s -> k es. n /\ t ec. U -> ~ foldVal t (sp_back R) k s"
			'(Lsyl (!! eal t) (!! eal k)))
		(theorem F sp_safeI ((R U class) (G wff) (n s set) (bound k t set) (h #"(G /\ (k es. n /\ t ec. U)) /\ foldVal t (sp_back R) k s -> ~ foldVal t (sp_back R) k s"))
			#"G -> sp_safe R U n s"
			'(!! iald k (!! iald t (exp (Lsyl inot (exp h))))))
		(theorem F sp_trIn ((bound n set) (i set) (bound j set)) #"finiteNat n -> i es. n -> j es. i -> j es. n"
			(named '(Lsyl (!! get i1 (bi1d (imeqd elemEq (imeq1d sp_flipE)))) (!! iald i1 (syl6 (!! sp_tiIn j) (Lsyl (!! sp_tiAt i1) (!! sp_trAll n)))))))
		(theorem F pub sp_safeLess ((R U class) (bound n set) (m s set)) #"finiteNat n /\ m es. n -> sp_safe R U n s -> sp_safe R U m s"
			(named '(exp (!! iald k (!! iald t (syld (exp (iand (Lsyl (imp (imp (!! sp_trIn n k))) (iand anll anrl)) anrr)) (Lsyl (!! sp_safeAt k t) anr)))))))
		(theorem F sp_finEl ((bound n k set)) #"finiteNat n -> k es. n -> finiteNat k" (named '(syl6 sp_tiFin (Lsyl (!! sp_tiAt k) (!! sp_trAll n)))))
		(theorem F sp_trOf ((bound n set) (i j set)) #"finiteNat n -> i es. n -> j es. i -> j es. n"
			(named '(Lsyl (!! get j1 (bi1d (imeq2d (imeqd elemEq elemEq)))) (!! iald j1 (!! sp_trIn n j1)))))
		(theorem F sp_elemB ((U class) (a b set)) #"a =s b -> (a ec. U <-> b ec. U)" '(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F sp_use ((bound x set) (G Q wff) (P (wff x)) (n #"G -> E. x P") (h #"(G /\ P) -> Q")) #"G -> Q"
			'(Lmpd n (Lcom12 (!! eex x (expcom h)))))
		(theorem F sp_foldInit ((a b set) (R class) (n v set)) #"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(named '(!! exeqd C1 (aneq2d (!! aleqd I1 (imeq1d (aneq1d (!! aleqd e1 (imeq2d (imeqd cellR cellR))))))))))
		(theorem F sp_safeOf ((R U class) (n s a v set)) #"sp_safe R U n s -> a es. n /\ v ec. U -> ~ foldVal v (sp_back R) a s"
			'(Lsyl (!! get k1 (bi1d (imeqd (aneq1d elemEq) (noteqd foldL)))) (!! iald k1 (Lsyl (!! get t1 (bi1d (imeqd (aneq2d sp_elemB) (noteqd sp_foldInit)))) (!! eal k1)))))
		(theorem F sp_safeEq ((R U class) (n s u set)) #"s =s u -> (sp_safe R U n s <-> sp_safe R U n u)"
			(named '(!! aleqd k (!! aleqd t (imeq2d (noteqd foldR))))))
		(theorem F sp_nextAt ((R U class) (n s u set) (bound t set)) #"A. t (iterEdge s t R -> sp_safe R U n t) -> iterEdge s u R -> sp_safe R U n u"
			'(!! get t (bi1d (imeqd edgeR sp_safeEq))))
		# `k < n + 1` steps back from `v` to `s`: none, or the last one from `b`, which is safe
		(theorem F sp_stepZero ((U class) (G q wff) (s v k set) (hu #"G -> ~ s ec. U") (hv #"G -> v ec. U")) #"G /\ (zEmpty k /\ s =s v) -> q"
			'(sylc absurd (Lsyl hu anl) (sylc ax_8b (Lsyl eqcom anrr) (Lsyl hv anl))))
		(theorem F sp_stepLess ((bound n set) (G (wff n)) (a k m set) (hf #"G -> finiteNat n") (hs #"G -> zSucc n m") (hk #"G -> k es. m") (ha #"G -> zSucc a k"))
			#"G -> a es. n"
			(proof
				(ak #"G -> a es. k" (mpbird (Lsyl succMember ha) (La1i (orr (ax_mp eqid Lid)))))
				(Lmpd (mpbid (Lsyl succMember hs) hk) (eord (exp (Lmpd (Lsyl ak anl) (Lmpd anr (Lsyl (!! sp_trOf n) (Lsyl hf anl))))) (exp (mpbid (Lsyl sp_flipE anr) (Lsyl ak anl)))))))
		(theorem F sp_stepSucc ((R U class) (bound n t set) (G (wff n t)) (q wff) (s v k m a b set)
				(hf #"G -> finiteNat n") (hs #"G -> zSucc n m") (hn #"G -> A. t (iterEdge s t R -> sp_safe R U n t)") (hk #"G -> k es. m") (hv #"G -> v ec. U")
				(h1 #"G -> foldVal v (sp_back R) a b") (h2 #"G -> zSucc a k") (h3 #"G -> iterEdge b s (sp_back R)"))
			#"G -> q"
			(proof
				(sb #"G -> sp_safe R U n b" (sylc (!! sp_nextAt t) hn (Lsyl (bi1i sp_backAt) h3)))
				(no #"G -> ~ foldVal v (sp_back R) a b" (sylc sp_safeOf sb (iand (sp_stepLess hf hs hk h2) hv)))
				(sylc absurd no h1)))
		(theorem F sp_unfold ((R class) (z s set) (bound k v a b set))
			#"foldVal z R k s -> (zEmpty k /\ s =s z) \/ E. a E. b (foldVal z R a b /\ zSucc a k /\ iterEdge b s R)"
			(proof
				(eq #"v =s s -> ((zEmpty k /\ v =s z) \/ E. a E. b (foldVal z R a b /\ zSucc a k /\ iterEdge b v R) <-> (zEmpty k /\ s =s z) \/ E. a E. b (foldVal z R a b /\ zSucc a k /\ iterEdge b s R))"
					(bitrd (oreq1d (aneq2d eqeq1)) (oreq2d (!! exeqd a (!! exeqd b (aneq2d edgeR))))))
				(!! get v (bi1d (imeqd foldR eq)) (!! ax_gen v (bi1i (!! foldUnfold k v))))))
		(theorem F sp_stepNo ((R U class) (bound n t k set) (G (wff n t k)) (s v m set)
				(hf #"G -> finiteNat n") (hs #"G -> zSucc n m") (hu #"G -> ~ s ec. U") (hn #"G -> A. t (iterEdge s t R -> sp_safe R U n t)")
				(hk #"G -> k es. m") (hv #"G -> v ec. U") (h #"G -> foldVal v (sp_back R) k s"))
			#"G -> ~ foldVal v (sp_back R) k s"
			(proof
				(two #"G /\ (foldVal v (sp_back R) a1 b1 /\ zSucc a1 k /\ iterEdge b1 s (sp_back R)) -> ~ foldVal v (sp_back R) k s"
					(!! sp_stepSucc n t (Lsyl hf anl) (Lsyl hs anl) (Lsyl hn anl) (Lsyl hk anl) (Lsyl hv anl) (Lsyl anll anr) (Lsyl anlr anr) (Lsyl anr anr)))
				(Lmpd (Lsyl (!! sp_unfold k v1 a1 b1) h) (eord (exp (sp_stepZero hu hv)) (Lcom12 (!! eex a1 (!! eex b1 (expcom two))))))))
		(theorem F pub sp_safeStep ((R U class) (s set) (bound n m t set))
			#"(finiteNat n /\ zSucc n m) /\ (~ s ec. U /\ A. t (iterEdge s t R -> sp_safe R U n t)) -> sp_safe R U m s"
			'(!! sp_safeI k1 t1 (!! sp_stepNo n t k1 (Lsyl anll (Lsyl anl anl)) (Lsyl anlr (Lsyl anl anl)) (Lsyl anrl (Lsyl anl anl)) (Lsyl anrr (Lsyl anl anl)) (Lsyl anrl anl) (Lsyl anrr anl) anr)))
		(def F local sp_low ((P class) (n set) (dummy m set)) wff #"finiteNat n /\ A. m (m es. n -> m ec. P)")
		(theorem F sp_lowI ((P class) (G wff) (n set) (bound m set) (ha #"G -> finiteNat n") (hb #"G -> m es. n -> m ec. P")) #"G -> sp_low P n"
			'(iand ha (!! iald m hb)))
		(theorem F sp_lowEl ((P class) (n set) (bound m set)) #"sp_low P n -> m es. n -> m ec. P" '(Lsyl (!! eal m) anr))
		(theorem F sp_lowFin ((P class) (n set)) #"sp_low P n -> finiteNat n" (named 'anl))
		(theorem F sp_lowAt ((P class) (a set) (bound n set)) #"a ec. {n | sp_low P n} <-> sp_low P a"
			(named '(!! mBeta n (aneqd bFin (!! aleqd m (imeq1d sp_flipE))))))
		(def F local sp_rule ((P class) (dummy n m set)) wff #"A. n (finiteNat n /\ A. m (m es. n -> m ec. P) -> n ec. P)")
		(theorem F sp_lowUse ((P class) (a set)) #"sp_rule P -> sp_low P a -> a ec. P"
			(named '(!! get n (bi1d (imeqd (aneqd bFin (!! aleqd m (imeq1d sp_flipE))) sp_elemB)))))
		(theorem F sp_lowStep ((P class) (bound a b set)) #"sp_rule P /\ (sp_low P a /\ zSucc a b) -> sp_low P b"
			(proof
				(here #"sp_rule P /\ (sp_low P a /\ zSucc a b) -> a ec. P" (sylc sp_lowUse anl anrl))
				(!! sp_lowI m1 (sylc finiteStep (Lsyl sp_lowFin anrl) anrr)
					(syld (bi1d (Lsyl succMember anrr)) (eord (Lsyl (!! sp_lowEl m1) anrl) (exp (sylc ax_8b (Lsyl eqcom anr) (Lsyl here anl))))))))
		(theorem F sp_belowAt ((P class) (bound n set)) #"sp_rule P -> finiteNat n -> n ec. P"
			(proof
				(ind #"sp_rule P -> zIndC {x1 | sp_low P x1}"
					(iand (La1i (!! ax_gen z1 (Lsyl (bi2i (!! sp_lowAt x1)) (!! sp_lowI m1 finiteZero (Lsyl absurd sp_noEl)))))
						(!! iald a1 (!! iald b1 (exp (exp (Lsyl (bi2i (!! sp_lowAt x1)) (Lsyl (!! sp_lowStep a1 b1) (iand anll (iand (Lsyl (bi1i (!! sp_lowAt x1)) anlr) anr))))))))))
				(syld (syl6 (bi1i (!! sp_lowAt x1)) (Lsyl finiteInduction ind)) sp_lowUse)))
		(theorem F pub sp_below ((P class) (k set) (bound n m set))
			#"A. n (finiteNat n /\ A. m (m es. n -> m ec. P) -> n ec. P) -> finiteNat k -> k ec. P"
			(named '(Lsyl (!! get n1 (bi1d (imeqd bFin sp_elemB))) (! iald n1 (sp_rule P) _ (!! sp_belowAt n1)))))
		(def F local sp_all ((R U class) (s set) (dummy n set)) wff #"A. n (finiteNat n -> sp_safe R U n s)")
		(theorem F sp_allAt ((R U class) (s set) (bound n set)) #"sp_all R U s -> finiteNat n -> sp_safe R U n s" '(!! eal n))
		(theorem F sp_allEq ((R U class) (s u set)) #"s =s u -> (sp_all R U s <-> sp_all R U u)" (named '(!! aleqd n (imeq2d sp_safeEq))))
		# 1 step on: `k` steps back from `t` to `w` are `j`, 1 more, to `v`
		(theorem F sp_backNo ((R U class) (bound v w k j m set) (G q (wff v w k j m)) (t set)
				(ha #"G -> sp_all R U v") (he #"G -> iterEdge v w R") (hk #"G -> finiteNat k") (hu #"G -> t ec. U")
				(h #"G -> foldVal t (sp_back R) k w") (h1 #"G -> zSucc k j") (h2 #"G -> zSucc j m"))
			#"G -> q"
			(proof
				(on #"G -> foldVal t (sp_back R) j v" (Lmpd (Lsyl (bi2i sp_backAt) he) (sylc foldSucc h h1)))
				(sf #"G -> sp_safe R U m v" (sylc (!! sp_allAt m) ha (sylc finiteStep (sylc finiteStep hk h1) h2)))
				(no #"G -> ~ foldVal t (sp_back R) j v" (sylc sp_safeOf sf (iand (mpbird (Lsyl succMember h2) (La1i (orr (ax_mp eqid Lid)))) hu)))
				(sylc absurd no on)))
		(def F local sp_way ((R U class) (v w k t set)) wff #"(sp_all R U v /\ iterEdge v w R) /\ ((finiteNat k /\ t ec. U) /\ foldVal t (sp_back R) k w)")
		(theorem F sp_wayNo ((R U class) (bound v w k set) (t set) (q (wff v w k))) #"sp_way R U v w k t -> q"
			(quote (!! sp_use j1 (La1i (!! successorExists j1)) (!! sp_use m1 (La1i (!! successorExists m1))
				(!! sp_backNo v w k j1 m1 (Lsyl anll anll) (Lsyl anlr anll) (Lsyl (Lsyl anll anr) anll) (Lsyl (Lsyl anlr anr) anll) (Lsyl anrr anll) anlr anr)))))
		(theorem F sp_allNext ((R U class) (bound v w set)) #"sp_all R U v /\ iterEdge v w R -> sp_all R U w"
			(proof
				(fk #"((sp_all R U v /\ iterEdge v w R) /\ finiteNat n1) /\ (k1 es. n1 /\ t1 ec. U) -> finiteNat k1"
					(sylc (!! sp_finEl n1) (Lsyl anr anl) anrl))
				(!! iald n1 (exp (!! sp_safeI k1 t1 (Lsyl (!! sp_wayNo v w k1) (iand (Lsyl anll anl) (iand (iand (Lsyl fk anl) (Lsyl anrr anl)) anr))))))))
		(theorem F sp_allGood ((R U class) (s set)) #"sp_all R U s -> ~ s ec. U"
			(proof
				(on #"((sp_all R U s /\ s ec. U) /\ zEmpty z1) /\ zSucc z1 m1 -> ~ foldVal s (sp_back R) z1 s"
					(sylc sp_safeOf (sylc (!! sp_allAt m1) (Lsyl anll anl) (sylc finiteStep (Lsyl finiteZero anlr) anr))
						(iand (mpbird (Lsyl succMember anr) (La1i (orr (ax_mp eqid Lid)))) (Lsyl anlr anl))))
				(inotda (!! sp_use z1 (La1i (!! emptySet z1)) (!! sp_use m1 (La1i (!! successorExists m1)) (sylc absurd on (Lsyl foldZero anlr)))))))
		(theorem F sp_allC ((R U class) (n t set) (bound a b set)) #"iterEdge n t (relationClass a b (sp_all R U b)) <-> sp_all R U t"
			'(!! relationAt a b (exp (Lsyl sp_allEq anr))))
		(theorem F sp_allStable ((R U class) (s set) (bound a b set)) #"sp_all R U s -> foldStable s R (relationClass a b (sp_all R U b))"
			(named '(iand (!! iald e1 (exp (Lsyl (bi2i (!! sp_allC a b)) anl)))
				(La1i (!! ax_gen n1 (!! ax_gen m1 (!! ax_gen v1 (!! ax_gen w1 (exp (exp (Lsyl (bi2i (!! sp_allC a b)) (Lsyl (!! sp_allNext v1 w1) (iand (Lsyl (bi1i (!! sp_allC a b)) anll) anr)))))))))))))
		(theorem F pub sp_sound ((R U class) (s k t set) (bound n set))
			#"A. n (finiteNat n -> sp_safe R U n s) -> foldVal s R k t -> ~ t ec. U"
			(proof
				(all #"sp_all R U s -> foldVal s R k t -> sp_all R U t" (syl6 (bi1i (!! sp_allC a1 b1)) (Lsyl foldInduction (!! sp_allStable a1 b1))))
				(syl6 sp_allGood all)))
))
