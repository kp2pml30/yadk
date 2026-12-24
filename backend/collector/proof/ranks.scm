# Each list of types has the maps that count its `any`s and all others
(define-library (backend collector proof ranks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim)
		(only (backend collector proof kept) all inst)
		(only (backend object proof eval) equation)
		(prefix (only (backend object proof jump) F) backend/object/proof/jump:)
		(prefix (only (backend collector proof lists) F) backend/collector/proof/lists:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/ranks"))
		(import-unit F backend/object/proof/jump:F)
		(import-unit F backend/collector/proof/lists:F)
		(define str string-append)
		(define bound-at #"(pNat j /\ (~ paLT j D /\ ~ paLT Z j)) /\ (pNat x /\ (~ paLT x Y /\ ~ paLT W x))")
		(define both-at #"((pr j t e. T /\ t e. Q) /\ pr j x e. F) /\ ((pr i s e. T /\ s e. Q) /\ pr i x e. F) -> j = i")
		(def F cgv_onto ((Q T F Y W class) (dummy i j t set)) wff #"A. i ((pNat i /\ (~ paLT i Y /\ paLT i W)) -> E. j E. t ((pr j t e. T /\ t e. Q) /\ pr j i e. F))")
		(def F cgv_sole ((Q T F class) (dummy j t i s x set)) wff (str "A. j A. t A. i A. s A. x (" both-at ")"))
		(def F cgv_ranks ((Q T F D Y Z W class) (dummy j t x set)) wff
			(str #"(((cgr_rank Q T F /\ pNat W) /\ (pr D Y e. F /\ pr Z W e. F)) /\ (A. j A. x (pr j x e. F -> " bound-at
				#") /\ A. j A. t ((pNat j /\ ~ paLT j D) /\ pr j t e. T -> E. x pr j x e. F))) /\ (cgv_onto Q T F Y W /\ cgv_sole Q T F)"))
		(def F local cgv_counts ((Q T S L C class) (dummy d y f set)) wff
			#"A. d A. y (((pNat d /\ pNat y) /\ cgr_tail S T d) -> E. f cgv_ranks Q T f d y (pAdd d L) (pAdd y C))")
		(define F (congr-lemmas F '((cgv_ranks 7 #t) (cgv_counts 5 #t))))
		(theorem F cgsv_tailC ((S T D E class)) #"D = E -> (cgr_tail S T D <-> cgr_tail S T E)" (proof (by congr)))
		(theorem F cgsv_mapC ((S T class)) #"S = T -> (abp_ybMap S <-> abp_ybMap T)" (proof (by congr)))

		# --Maps with 1 more value
		(theorem F cgv_setE ((G D Y A W class) (hA #"xSet A") (hW #"xSet W")) #"pr A W e. yb_set G D Y -> A = D /\ W = Y \/ ~ A = D /\ pr A W e. G" '(bi1i (obl_setAt hA hW)))
		(theorem F cgv_setThere ((G D Y A W class) (hA #"xSet A") (hW #"xSet W")) #"~ A = D /\ pr A W e. G -> pr A W e. yb_set G D Y" '(Lsyl (bi2i (obl_setAt hA hW)) orr))
		# from P of a pair in the map, ON-HERE or ON-THERE in the context with what is known of it
		(define (either p on-here on-there) `(Lmpd (Lsyl (cgv_setE ,V ,V) ,p) (eord (exp ,on-here) (exp ,on-there))))
		(theorem F cgv_setMap ((G class) (d y set) (bound x v u set)) #"abp_ybMap G -> abp_ybMap (yb_set G d y)"
			(named (all '(x v u) `(exp (exp ,(either 'anlr
				(either '(Lsyl anr anl) '(mEqTrd (Lsyl anrr anl) (opsSym anrr)) '(sylc absurd anrl (Lsyl anrl anl)))
				(either '(Lsyl anr anl) '(sylc absurd (Lsyl anrl anl) anrl) (mps '(!! cgv_mapAt x v u) (pth 'anl 'anl 'anl 'anl) '(Lsyl anrr anl) 'anrr))))))))
		(theorem F cgv_mapNone ((bound x v u set)) "T. -> abp_ybMap mz" (named (all '(x v u) '(exp (exp (Lsyl obl_inNone anlr))))))

		# --Parts by name
		(theorem F cgv_ranksRank ((Q T F D Y Z W class)) #"cgv_ranks Q T F D Y Z W -> cgr_rank Q T F /\ pNat W" (named (pth 'anl 'anl 'anl)))
		(theorem F cgv_ranksTurn ((Q T F D Y Z W class)) #"cgv_ranks Q T F D Y Z W -> cgv_onto Q T F Y W /\ cgv_sole Q T F" (named 'anr))
		(theorem F cgv_ontoAt ((Q T F Y W class) (bound i j t set)) #"cgv_onto Q T F Y W -> pNat i /\ (~ paLT i Y /\ paLT i W) -> E. j E. t ((pr j t e. T /\ t e. Q) /\ pr j i e. F)" (named (inst '(i))))
		(theorem F cgv_soleAt ((Q T F class) (bound j t i s x set)) (str "cgv_sole Q T F -> " both-at) (named (inst '(j t i s x))))
		(theorem F cgv_ranksEnds ((Q T F D Y Z W class)) #"cgv_ranks Q T F D Y Z W -> pr D Y e. F /\ pr Z W e. F" (named (pth 'anl 'anl 'anr)))
		(theorem F cgv_ranksIn ((Q T F D Y Z W class) (bound j x set)) (str "cgv_ranks Q T F D Y Z W -> pr j x e. F -> " bound-at) (named `(Lsyl ,(inst '(j x)) ,(pth 'anl 'anr 'anl))))
		(theorem F cgv_ranksInC ((Q T F D Y Z W J X class) (bound j x set) (hJ #"xSet J") (hX #"xSet X"))
			#"cgv_ranks Q T F D Y Z W -> pr J X e. F -> (pNat J /\ (~ paLT J D /\ ~ paLT Z J)) /\ (pNat X /\ (~ paLT X Y /\ ~ paLT W X))"
			(of-names '((j hJ) (x hX)) '(imp (cgv_ranks Q T F D Y Z W) (imp (wcel (pr j x) F) (and (and (pNat j) (and (not (paLT j D)) (not (paLT Z j)))) (and (pNat x) (and (not (paLT x Y)) (not (paLT W x)))))))
				'(!! cgv_ranksIn j x)))
		(theorem F cgv_ranksHas ((Q T F D Y Z W class) (bound j t x set)) #"cgv_ranks Q T F D Y Z W -> (pNat j /\ ~ paLT j D) /\ pr j t e. T -> E. x pr j x e. F"
			(named `(Lsyl ,(inst '(j t)) ,(pth 'anl 'anr 'anr))))
		(theorem F cgv_rankAt ((Q T F class) (bound j t x set)) #"cgr_rank Q T F -> (pr j t e. T /\ pr j x e. F) -> pr (ms j) (ws_if (t e. Q) (ms x) x) e. F" (named `(Lsyl ,(inst '(j t x)) anr)))

		# --Numbers
		(theorem F cgv_msBelow ((D J class)) #"(pNat D /\ pNat J) /\ ~ paLT J (ms D) -> paLT D J" (proof (by lia :cert ((0 1)))))
		(theorem F cgv_msUnder ((D J class)) #"(pNat D /\ pNat J) /\ ~ paLT J (ms D) -> paLT D (ms J)" (proof (by lia :cert ((0 1)))))
		(theorem F cgv_notUnder ((D J class)) #"(pNat D /\ pNat J) /\ ~ paLT J (ms D) -> ~ paLT J D" (proof (by lia :cert ((0 1)))))
		(theorem F cgv_notSelf ((D class)) #"pNat D -> ~ paLT D D" (proof (by lia)))
		(theorem F cgv_neBelow ((D J class)) #"(pNat D /\ pNat J) /\ ~ paLT J (ms D) -> ~ J = D" '(Lsyl cgr_neLt (iand anll (Lsyl orr cgv_msBelow))))
		(theorem F cgv_msOther ((D J class)) #"(pNat D /\ pNat J) /\ ~ paLT J (ms D) -> ~ ms J = D" '(Lsyl cgr_neLt (iand anll (Lsyl orr cgv_msUnder))))
		(theorem F cgv_msHere ((D class)) #"pNat D -> ~ ms D = D" '(Lsyl cgr_neLt (iand Lid (Lsyl orr ordLtSuccSelf))))
		(theorem F cgv_notMs ((J D class)) #"(pNat J /\ pNat D) /\ (~ paLT J D /\ ~ J = D) -> ~ paLT J (ms D)"
			'(casesd (exp (Lmpd (Lsyl cgv_ltMs (iand anll anr)) (eord (exp (sylc absurd (Lsyl anl (Lsyl anr anll)) anr)) (exp (sylc absurd (Lsyl anr (Lsyl anr anll)) anr))))) (exp anr)))
		(theorem F cgv_ifNat ((p wff) (Y class)) #"pNat Y -> pNat (ws_if p (ms Y) Y)"
			'(casesd (exp (mpbird (Lsyl obl_natC (Lsyl ws_ifT anr)) (Lsyl pSuccNat anl))) (exp (mpbird (Lsyl obl_natC (Lsyl ws_ifF anr)) anl))))
		(theorem F cgv_ifUp ((p wff) (Y W class)) #"(pNat Y /\ pNat W) /\ ~ paLT W (ws_if p (ms Y) Y) -> ~ paLT W Y"
			(let ((to (λ (eq) `(mpbid (noteqd (Lsyl ordLtCongR (Lsyl ,eq anr))) anlr)))) `(casesd (exp (Lsyl cgv_notUnder (iand anll ,(to 'ws_ifT)))) (exp ,(to 'ws_ifF)))))
		(theorem F cgv_ifAdd ((p wff) (Y C class)) #"pNat Y /\ pNat C -> pAdd Y (ws_if p (ms C) C) = pAdd (ws_if p (ms Y) Y) C"
			'(casesd (exp (mEqTrd (Lsyl Taddeq2 (Lsyl ws_ifT anr)) (mEqTrd (Lsyl cgr_tailSum anl) (opsSym (Lsyl Taddeq1 (Lsyl ws_ifT anr))))))
				(exp (mEqTrd (Lsyl Taddeq2 (Lsyl ws_ifF anr)) (opsSym (Lsyl Taddeq1 (Lsyl ws_ifF anr)))))))
		(theorem F cgv_setC ((A B class)) #"A = B -> (xSet A <-> xSet B)" (proof (by congr)))
		(theorem F cgv_ifSet ((p wff) (x set)) #"xSet (ws_if p (ms x) x)"
			`(ax_mp tru (casesd (exp (mpbird (Lsyl cgv_setC (Lsyl ws_ifT anr)) (La1i obl_msSet))) (exp (mpbird (Lsyl cgv_setC (Lsyl ws_ifF anr)) (La1i ,V))))))
		(theorem F cgv_natIs ((A class) (bound z set)) #"pNat A -> E. z A = z" '(!! eximi z (opsSym anr)))
		(theorem F cgv_ifGap ((p wff) (Y I class)) #"((pNat Y /\ pNat I) /\ ~ paLT I Y) /\ paLT I (ws_if p (ms Y) Y) -> p /\ I = Y"
			`(casesd (exp (iand anr (Lmpd (Lsyl cgv_ltMs (iand (iand ,(pth 'anl 'anl 'anl 'anr) ,(pth 'anl 'anl 'anl 'anl)) (mpbid (Lsyl ordLtCongR (Lsyl ws_ifT anr)) anlr)))
					(eord (exp (sylc absurd ,(pth 'anl 'anl 'anl 'anr) anr)) (exp anr)))))
				(exp (sylc absurd ,(pth 'anl 'anl 'anr) (mpbid (Lsyl ordLtCongR (Lsyl ws_ifF anr)) anlr)))))
		(theorem F cgv_ifHere ((p wff) (Y X I class)) #"(p /\ X = ws_if p (ms Y) Y) /\ (pNat Y /\ I = Y) -> paLT I X"
			'(mpbird (Lsyl cgr_ltC anrr) (mpbird (Lsyl ordLtCongR (mEqTrd anlr (Lsyl ws_ifT anll))) (Lsyl ordLtSuccSelf anrl))))

		# --The end of the list, and 1 position more
		(theorem F cgv_ontoNone ((Q T F class) (y set) (bound i j t set)) "T. -> cgv_onto Q T F y y" (named (all '(i) '(exp (sylc absurd (Lsyl anl (Lsyl anr anr)) (Lsyl anr (Lsyl anr anr)))))))
		(define pair-1 (pth 'anl 'anr))
		(define pair-2 (pth 'anr 'anr))
		(theorem F cgv_soleOne ((Q T class) (d y set) (bound j t i s x set)) "T. -> cgv_sole Q T (yb_set mz d y)"
			(named (all '(j t i s x) `(exp ,(either `(Lsyl ,pair-1 anr) (either `(Lsyl ,pair-2 anlr) '(mEqTrd (Lsyl anrl anl) (opsSym anrl)) '(Lsyl obl_inNone anrr)) '(Lsyl obl_inNone anrr))))))
		(theorem F cgv_ranksEnd ((Q T class) (d y set) (bound j t x i set)) #"(pNat d /\ pNat y) /\ cgr_tail mz T d -> cgv_ranks Q T (yb_set mz d y) d y d y"
			(let ((d-nat (pth 'anl 'anl 'anl 'anl)) (y-nat (pth 'anl 'anl 'anl 'anr)) (here `(La1i (cgr_here ,V ,V))) (none '(Lsyl obl_inNone anrr)))
				(named `(iand (iand (iand (iand (iand (Lsyl cgv_setMap (Lsyl cgv_mapNone (La1i tru))) ,(all '(j t x) `(exp ,(either 'anrr
								`(sylc absurd (mpbird (noteqd (Lsyl cgr_ltC anrl)) (Lsyl cgv_notSelf ,d-nat))
									(Lsyl (!! cgr_tailEnd i) (iand (iand ,(pth 'anl 'anl 'anr) ,d-nat) (iand (mpbird (Lsyl obl_natC anrl) ,d-nat) (Lsyl anl anlr)))))
								none)))) anlr) (iand ,here ,here))
						(iand ,(all '(j x) `(exp ,(either 'anr
								`(iand (iand (mpbird (Lsyl obl_natC anrl) ,d-nat) (iand (mpbird (noteqd (Lsyl cgr_ltC anrl)) (Lsyl cgv_notSelf ,d-nat)) (mpbird (noteqd (Lsyl ordLtCongR anrl)) (Lsyl cgv_notSelf ,d-nat))))
									(iand (mpbird (Lsyl obl_natC anrr) ,y-nat) (iand (mpbird (noteqd (Lsyl cgr_ltC anrr)) (Lsyl cgv_notSelf ,y-nat)) (mpbird (noteqd (Lsyl ordLtCongR anrr)) (Lsyl cgv_notSelf ,y-nat)))))
								none)))
							,(all '(j t) `(exp (sylc absurd ,(pth 'anr 'anl 'anr) (Lsyl (!! cgr_tailEnd i) (iand (iand anlr ,(pth 'anl 'anl 'anl)) (iand ,(pth 'anr 'anl 'anl) anrr))))))))
						(iand (La1i (ax_mp tru cgv_ontoNone)) (La1i (ax_mp tru cgv_soleOne)))))))
		(theorem F cgv_ranksStep ((Q T U Y class) (d y f z w set) (bound j s x a b c t i set) (hU #"xSet U") (hY #"xSet Y"))
			#"((pNat d /\ pNat y) /\ (abp_ybMap T /\ pr d U e. T)) /\ (cgv_ranks Q T f (ms d) Y z w /\ Y = ws_if (U e. Q) (ms y) y) -> cgv_ranks Q T (yb_set f d y) d y z w"
			(let* ((g (λ (n . path) (apply pth (cons (up n) path)))) (d-nat (λ (n) (g n 'anl 'anl 'anl))) (y-nat (λ (n) (g n 'anl 'anl 'anr))) (ranks (λ (n) (g n 'anr 'anl)))
					(rank (λ (n) `(Lsyl anl (Lsyl cgv_ranksRank ,(ranks n))))) (w-nat (λ (n) `(Lsyl anr (Lsyl cgv_ranksRank ,(ranks n))))) (ends (λ (n) `(Lsyl cgv_ranksEnds ,(ranks n))))
					(in-of (λ (n p) (mps '(!! cgv_ranksIn j x) (ranks n) p))) (y-in (λ (n) (mps '(!! cgv_ranksInC j x obl_msSet hY) (ranks n) `(Lsyl anl ,(ends n)))))
					# F of the numbers `d` and that of a pair of `f`, by its bounds IN
					(far-by (λ (n in f) `(Lsyl ,f (iand (iand ,(d-nat n) (Lsyl anll ,in)) (Lsyl anl (Lsyl anlr ,in)))))) (far (λ (n p f) (far-by n (in-of n p) f)))
					(last (λ (n) `(Lsyl anr ,(ends n)))) (far-last (λ (n f) (far-by n (mps `(!! cgv_ranksInC j x ,V ,V) (ranks n) (last n)) f)))
					(y-is (λ (n) (g n 'anr 'anr))) (up-y (λ (n w-nat p) `(Lsyl cgv_ifUp (iand (iand ,(y-nat n) ,w-nat) (mpbid (noteqd (Lsyl ordLtCongR ,(y-is n))) ,p)))))
					(gap `(Lsyl cgv_ifGap (iand (iand (iand ,(y-nat 2) ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr 'anl)) (mpbid (Lsyl ordLtCongR ,(y-is 2)) anr))))
					(bounds-of (λ (n names p) (mps `(!! cgv_ranksIn ,@names) (ranks n) p)))
					(apart (λ (n names p) (far-by n (bounds-of n names p) 'cgv_neBelow)))
					# not both at `d`, by IS and X-IS for the pair PAIR of the 2, and in `f`, by P: a number of `f` is not that of `d`
					(twice (λ (pair is x-is names p) (let ((mine (λ path (apply pth (cons (up 2) (cons 'anr (cons (if (equal? pair pair-1) 'anl 'anr) path)))))))
						`(sylc absurd (Lsyl anl (Lsyl anrr ,(bounds-of 3 names p))) (Lsyl cgv_ifHere (iand (iand (mpbid (Lsyl obl_elL ,(mps `(!! cgv_mapIs a b c ,V ,V hU) (g 3 'anl 'anr 'anl)
							`(sylc xElL (sylc xPairEq ,is ,same) ,(mine 'anl 'anl)) (g 3 'anl 'anr 'anr))) ,(mine 'anl 'anr)) ,(y-is 3)) (iand ,(y-nat 3) ,x-is))))))))
				(named `(iand (iand (iand (iand (iand (Lsyl cgv_setMap (Lsyl cgv_rankMap ,(rank 0))) ,(all '(j s x) `(exp ,(either 'anrr
								`(Lsyl (cgv_setThere obl_msSet cgv_ifSet) (iand (mpbird (noteqd (Teqeqd (Lsyl Tsuceq anrl) ,same)) (Lsyl cgv_msHere ,(d-nat 2)))
									(sylc xElL (sylc xPairEq (opsSym (Lsyl Tsuceq anrl)) (mEqTrd ,(g 2 'anr 'anr) (opsSym ,(mps 'ws_ifEq `(Lsyl obl_elL ,(mps `(!! cgv_mapIs a b c ,V ,V hU) (g 2 'anl 'anr 'anl)
											`(sylc xElL (sylc xPairEq anrl ,same) (Lsyl anl anlr)) (g 2 'anl 'anr 'anr))) '(Lsyl Tsuceq anrr) 'anrr))))
										(Lsyl anl ,(ends 2)))))
								`(Lsyl (cgv_setThere obl_msSet cgv_ifSet) (iand ,(far 2 'anrr 'cgv_msOther) ,(mps '(!! cgv_rankAt j s x) (rank 2) '(iand (Lsyl anl anlr) anrr))))))))
							,(w-nat 0)) (iand (La1i (cgr_here ,V ,V)) (Lsyl (cgv_setThere ,V ,V) (iand ,(far-last 0 'cgv_neBelow) ,(last 0)))))
						(iand ,(all '(j x) `(exp ,(either 'anr
								`(iand (iand (mpbird (Lsyl obl_natC anrl) ,(d-nat 2)) (iand (mpbird (noteqd (Lsyl cgr_ltC anrl)) (Lsyl cgv_notSelf ,(d-nat 2))) (mpbird (noteqd (Lsyl ordLtCongR anrl)) ,(far-last 2 'cgv_notUnder))))
									(iand (mpbird (Lsyl obl_natC anrr) ,(y-nat 2)) (iand (mpbird (noteqd (Lsyl cgr_ltC anrr)) (Lsyl cgv_notSelf ,(y-nat 2)))
										(mpbird (noteqd (Lsyl ordLtCongR anrr)) ,(up-y 2 (w-nat 2) `(Lsyl anr (Lsyl anrr ,(y-in 2))))))))
								`(iand (iand (Lsyl anll ,(in-of 2 'anrr)) (iand ,(far 2 'anrr 'cgv_notUnder) (Lsyl anr (Lsyl anlr ,(in-of 2 'anrr))))) (iand (Lsyl anrl ,(in-of 2 'anrr))
									(iand ,(up-y 2 `(Lsyl anrl ,(in-of 2 'anrr)) `(Lsyl anl (Lsyl anrr ,(in-of 2 'anrr)))) (Lsyl anr (Lsyl anrr ,(in-of 2 'anrr)))))))))
							,(all '(j s) `(exp (casesd (exp (!! xPut x ,V (sylc xElL (sylc xPairEq (opsSym anlr) (opsSym anr)) (La1i (cgr_here ,V ,V)))))
								(exp (Lmpd ,(mps '(!! cgv_ranksHas j s x) (ranks 2) `(iand (iand ,(pth 'anl 'anr 'anl 'anl) (Lsyl cgv_notMs (iand (iand ,(pth 'anl 'anr 'anl 'anl) ,(d-nat 2)) (iand ,(pth 'anl 'anr 'anl 'anr) anr)))) ,(pth 'anl 'anr 'anr)))
									(!! eximd x (exp (Lsyl (cgv_setThere ,V ,V) (iand anlr anr)))))))))))
						(iand ,(all '(i) `(exp (casesd
								(exp (!! xPut j ,V (!! xPut t hU (iand (iand (sylc xElL (sylc xPairEq (opsSym anlr) (opsSym anr)) ,(g 4 'anl 'anr 'anr)) (mpbird (Lsyl obl_elL anr) (Lsyl anl (Lsyl ,gap ,(up 2)))))
									(sylc xElL (sylc xPairEq (opsSym anlr) (opsSym (Lsyl anr (Lsyl ,gap ,(up 2))))) (La1i (cgr_here ,V ,V)))))))
								(exp (Lmpd ,(mps '(!! cgv_ontoAt i j t) `(Lsyl anl (Lsyl cgv_ranksTurn ,(ranks 2))) `(iand ,(pth 'anl 'anr 'anl) (iand anr ,(pth 'anl 'anr 'anr 'anr))))
									(!! eximd j (!! eximd t (exp (iand anrl (Lsyl (cgv_setThere ,V ,V) (iand ,(apart 3 '(j i) 'anrr) anrr)))))))))))
							,(all '(j t i s x) `(exp ,(either `(Lsyl ,pair-1 anr)
								(either `(Lsyl ,pair-2 anlr) '(mEqTrd (Lsyl anrl anl) (opsSym anrl)) (twice pair-1 '(Lsyl anrl anl) '(Lsyl anrr anl) '(i x) 'anrr))
								(either `(Lsyl ,pair-2 anlr) (twice pair-2 'anrl 'anrr '(j x) '(Lsyl anrr anl))
									(mps '(!! cgv_soleAt j t i s x) `(Lsyl anr (Lsyl cgv_ranksTurn ,(ranks 3))) `(iand (iand ,(g 2 'anr 'anl 'anl) (Lsyl anrr anl)) (iand ,(g 2 'anr 'anr 'anl) anrr))))))))))))

		# --The counts of a list
		(theorem F cgv_countsAt ((Q T S L C class) (bound d y f set)) #"cgv_counts Q T S L C -> ((pNat d /\ pNat y) /\ cgr_tail S T d) -> E. f cgv_ranks Q T f d y (pAdd d L) (pAdd y C)" (named (inst '(d y))))
		(theorem F cgv_countsAtC ((Q T S L C D Y class) (bound f d y set) (hD #"xSet D") (hY #"xSet Y"))
			#"cgv_counts Q T S L C -> ((pNat D /\ pNat Y) /\ cgr_tail S T D) -> E. f cgv_ranks Q T f D Y (pAdd D L) (pAdd Y C)"
			(let ((d-is (at 2 1)) (y-is (at 2 2)))
				`(ax_mp tru (!! opsUse d (La1i hD) (!! opsUse y (La1i hY) (mpbid
					(imeqd (La1i Lbiid) (imeqd (aneqd (aneqd (Lsyl obl_natC ,d-is) (Lsyl obl_natC ,y-is)) (Lsyl cgsv_tailC ,d-is))
						(!! exeqd f ,(congr 'congr_cgv_ranks same same same d-is y-is `(Lsyl Taddeq1 ,d-is) `(Lsyl Taddeq1 ,y-is)))))
					(La1i (!! cgv_countsAt d y f))))))))
		(define (set-of a) `(abp_setSet ,a (xSetP ,V ,V)))
		(theorem F cgv_countsNil ((Q T class) (bound d y f j t x i set)) "T. -> cgv_counts Q T mz mz mz"
			(named (all '(d y) `(exp (!! xPut f ,(set-of (num 0)) (mpbird ,(congr 'congr_cgv_ranks same same 'anr same same `(Dadd02 ,(pth 'anl 'anr 'anl 'anl)) `(Dadd02 ,(pth 'anl 'anr 'anl 'anr)))
				(Lsyl (!! cgv_ranksEnd j t x i) anlr)))))))
		(theorem F cgv_countsCons ((Q T U M L C class) (bound d y v g z w f j s t x a b c set) (hU #"xSet U"))
			#"(abp_ybMap T /\ (pNat L /\ pNat C)) /\ cgv_counts Q T M L C -> cgv_counts Q T (sxd_cons U M) (ms L) (ws_if (U e. Q) (ms C) C)"
			(let* ((g (λ (n . path) (apply pth (cons (up n) path))))
					(d-nat (λ (n) (g n 'anr 'anl 'anl))) (y-nat (λ (n) (g n 'anr 'anl 'anr))) (l-nat (λ (n) (g n 'anl 'anl 'anr 'anl))) (c-nat (λ (n) (g n 'anl 'anl 'anr 'anr)))
					(tail (λ (n) `(Lsyl (!! cgr_tailCons j t x hU) (iand ,(g n 'anr 'anr) ,(d-nat n))))) (v-is (λ (n) (g n 'anr)))
					(v-nat (λ (n) `(mpbird (Lsyl obl_natC ,(v-is n)) (Lsyl cgv_ifNat ,(y-nat (+ n 1)))))))
				(named (all '(d y) `(exp (!! opsUse v (La1i cgv_ifSet) (Lmpd ,(mps `(!! cgv_countsAtC g a b obl_msSet ,V) (pth 'anl 'anl 'anr) `(iand (iand (Lsyl pSuccNat ,(d-nat 1)) ,(v-nat 0)) (Lsyl anr ,(tail 1))))
					(!! opsElim g (exp (Lmpd (Lsyl (!! cgv_natIs z) (sylc pAddNat (Lsyl pSuccNat ,(d-nat 2)) ,(l-nat 2)))
						(!! opsElim z (exp (Lmpd (Lsyl (!! cgv_natIs w) (sylc pAddNat ,(v-nat 2) ,(c-nat 3)))
							(!! opsElim w (exp (!! xPut f ,(set-of V) (mpbird ,(congr 'congr_cgv_ranks same same 'anr same same
									`(mEqTrd (Lsyl cgr_tailSum (iand ,(d-nat 5) ,(l-nat 5))) ,(g 2 'anr))
									`(mEqTrd (Lsyl cgv_ifAdd (iand ,(y-nat 5) ,(c-nat 5))) (mEqTrd (Lsyl Taddeq1 (opsSym ,(v-is 4))) anlr)))
								(Lsyl (!! cgv_ranksStep j s x a b c t i hU ,V) (iand (iand ,(g 5 'anr 'anl) (iand ,(g 5 'anl 'anl 'anl) (Lsyl anl ,(tail 5))))
									(iand (mpbid ,(congr 'congr_cgv_ranks same same same same same (g 2 'anr) 'anlr) ,(g 3 'anr)) ,(v-is 4)))))))))))))))))))))

		# --By the type in front
		(define (cat . xs) (string->symbol (string-concatenate (map (λ (x) (if (symbol? x) (symbol->string x) x)) xs))))
		(define forms '(("Any" (sx_oAny)) ("Bv" (sx_oBv N1)) ("CodeOf" (sx_oCodeOf N1))))
		(generate F (λ (env mutation)
			(let ((eq (λ (name vars hyps l) (λ (b) (equation env (list (cat "cgv_eq_" b name) vars hyps (list 'cg_count (list (cat "sx_" b)) l)))))))
				(apply append (map (λ (b) (cons ((eq "Nil" '() '((sx_isList (sxt_OTy) (sx_Nil))) '(sx_Nil)) b)
						(map (λ (f) ((eq (car f) (if (equal? (car f) "Any") '(Z) '(N1 Z)) `((sx_isList (sxt_OTy) (sx_Cons ,(cadr f) Z))) `(sx_Cons ,(cadr f) Z)) b)) forms)))
					'("True" "False"))))))
		(define types-set '(ax_mp sxd_trSet sxd_from1Set))
		(define any-is '(mEqTrd (Lsyl congr_yod_ty anr) (La1i yod_tyAny)))
		(define (not-any dec ne) `(mpbird (noteqd (Teqeqd (mEqTrd (Lsyl congr_yod_ty anrr) (Lsyl ,dec anrl)) ,same)) (La1i ,ne)))
		(define bv-not (not-any 'yod_tyBv `(obl_bvNotAny ,nat)))
		(define code-not (not-any 'yod_tyCodeOf `(obl_codeNotAny ,types-set)))
		# IN and OUT prove in the context with the form of `o` that its type is of the side or not
		(define (count-ty bool) `(Lsyl (ax_mp ,bool cg_countTy) (Lsyl sx_isList__OTyInst (Lsyl anr anl))))
		(define (count-by b bool any? any bv code)
			(let* ((cons-of (λ (ty) `(Lsyl sx_isList__OTyInst (sylc sx_isList__OTy_Cons ,ty (Lsyl anr anl)))))
					(to (λ (name is ty in? p) `(mEqTrd (Lsyl natvEq (mEqTrd ,(mps 'cg_countEq same `(sylc sx_Cons_eq ,is ,same)) (Lsyl ,(cat "cgv_eq_" b name) ,(cons-of ty))))
						,(if in? `(mEqTrd (Lsyl sxa_incV ,(count-ty bool)) (opsSym (Lsyl ws_ifT ,p))) `(opsSym (Lsyl ws_ifF ,p)))))))
				`(Lmpd (Lsyl (!! obl_tyCases s) anl) (eord (eord
					(exp ,(to "Any" 'anr '(La1i sx_isOTy_oAny) any? any))
					(!! opsElim s (exp ,(to "Bv" 'anrr '(Lsyl sx_isOTy_oBv anrl) (not any?) bv)))) (!! opsElim s (exp ,(to "CodeOf" 'anrr '(Lsyl sx_isOTy_oCodeOf anrl) (not any?) code)))))))
		(define (count-stmt q b) (let ((n (str "(natv (cg_count " b " Z))"))) (str #"sx_isOTy o /\ sx_isList__OTy Z -> natv (cg_count " b " (sx_Cons o Z)) = ws_if (yod_ty o e. " q ") (ms " n ") " n)))
		(theorem F cgv_countAny ((Z class) (o set) (bound s set)) (count-stmt "cgr_isAny" "sx_True")
			(count-by "True" 'sx_isBool_True #true `(Lsyl (cgr_anyI sxd_trSet) ,any-is) `(mtd ,bv-not (La1i cgr_anyE)) `(mtd ,code-not (La1i cgr_anyE))))
		(theorem F cgv_countOther ((Z class) (o set) (bound s set)) (count-stmt "cgr_notAny" "sx_False")
			(count-by "False" 'sx_isBool_False #false `(mtd (Lsyl notnot1 ,any-is) (La1i cgr_notE)) `(Lsyl (cgr_notI sxd_trSet) ,bv-not) `(Lsyl (cgr_notI sxd_trSet) ,code-not)))

		# --All lists
		(def F local cgv_mapOk ((N class)) wff "abp_ybMap (yod_ty N)")
		(def F local cgv_anyOk ((T N class)) wff "abp_ybMap T -> cgv_counts cgr_isAny T (yod_ty N) (natv (list_len N)) (natv (cg_count sx_True N))")
		(def F local cgv_otherOk ((T N class)) wff "abp_ybMap T -> cgv_counts cgr_notAny T (yod_ty N) (natv (list_len N)) (natv (cg_count sx_False N))")
		(define F (congr-lemmas F '((cgv_mapOk 1 #t))))
		(define ok-eq `(imeqd (La1i Lbiid) ,(congr 'congr_cgv_counts same same 'congr_yod_ty '(Lsyl natvEq list_lenEq) `(Lsyl natvEq ,(mps 'cg_countEq same 'Lid)))))
		(theorem F cgv_anyOkEq ((T A B class)) "A = B -> (cgv_anyOk T A <-> cgv_anyOk T B)" ok-eq)
		(theorem F cgv_otherOkEq ((T A B class)) "A = B -> (cgv_otherOk T A <-> cgv_otherOk T B)" ok-eq)
		(define (induct eq nil step)
			`(Lsyl (!! sx_abE w v ,eq) (!! sx_isListInd o l (ax_mp ,nil (ax_mp sx_Nil_set (!! sx_abI w v ,eq)))
				(exp (exp (sylc (!! sx_abI w v ,eq) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl ,step (iand (iand (Lsyl sx_isOTy_elE (Lsyl sx_elOf anll)) (Lsyl sx_isList__OTyMem anlr)) (Lsyl (!! sx_abE w v ,eq) (Lsyl sx_elOf anr))))))))))
		(theorem F cgv_mapOkNil () "cgv_mapOk sx_Nil" '(ax_mp tru (mpbird (Lsyl cgsv_mapC (La1i yod_tyNil)) (!! cgv_mapNone x v u))))
		(theorem F cgv_mapOkCons ((o l set)) #"(sx_isOTy o /\ sx_isList__OTy l) /\ cgv_mapOk l -> cgv_mapOk (sx_Cons o l)" '(mpbird (Lsyl cgsv_mapC (Lsyl (imp yod_tyCons) anl)) (Lsyl obl_mapCons anr)))
		(theorem F pub cgv_typesMap ((N class)) "sx_isList sxt_OTy N -> abp_ybMap (yod_ty N)" (induct 'congr_cgv_mapOk 'cgv_mapOkNil 'cgv_mapOkCons))
		(define (nil-by eq) `(mpbird ,(congr 'congr_cgv_counts same same '(La1i yod_tyNil) '(La1i cgv_lenNil) `(La1i ,eq)) (La1i (ax_mp tru (!! cgv_countsNil d y f j t x i)))))
		(define (cons-by count bool)
			`(exp (mpbird ,(congr 'congr_cgv_counts same same `(Lsyl (imp yod_tyCons) anll) '(Lsyl anl (Lsyl cgv_lenCons anll)) `(Lsyl (!! ,count s) anll))
				(Lsyl (!! cgv_countsCons d y v g z w f j s t x a b c sxd_trSet) (iand (iand anr (iand (Lsyl anr (Lsyl cgv_lenCons anll)) (Lsyl natvNat (Lsyl (ax_mp ,bool cg_countTy) (Lsyl sx_isList__OTyInst (Lsyl anr anll)))))) (Lmpd anr anlr))))))
		(theorem F cgv_lenNil () "natv (list_len sx_Nil) = mz" '(ax_mp tru (mEqTrd (La1i (ax_mp (ax_mp (ax_mp sx_isList_Nil (ax_mp sxt_OTySized sx_isListSized)) sxa_lenN) natvEq)) (La1i natv_Z))))
		(theorem F cgv_anyOkNil ((T class)) "cgv_anyOk T sx_Nil" (nil-by '(ax_mp tru (mEqTrd (La1i (ax_mp (ax_mp sx_isList_Nil cgv_eq_TrueNil) natvEq)) (La1i natv_Z)))))
		(theorem F cgv_otherOkNil ((T class)) "cgv_otherOk T sx_Nil" (nil-by '(ax_mp tru (mEqTrd (La1i (ax_mp (ax_mp sx_isList_Nil cgv_eq_FalseNil) natvEq)) (La1i natv_Z)))))
		(theorem F cgv_anyOkCons ((T class) (o l set) (bound s d y v g z w f j t x a b c set)) #"(sx_isOTy o /\ sx_isList__OTy l) /\ cgv_anyOk T l -> cgv_anyOk T (sx_Cons o l)" (cons-by 'cgv_countAny 'sx_isBool_True))
		(theorem F cgv_otherOkCons ((T class) (o l set) (bound s d y v g z w f j t x a b c set)) #"(sx_isOTy o /\ sx_isList__OTy l) /\ cgv_otherOk T l -> cgv_otherOk T (sx_Cons o l)" (cons-by 'cgv_countOther 'sx_isBool_False))
		(define ok-names '(s d y v g z w f j t x a b c))
		(theorem F cgv_anyAll ((T N class)) "sx_isList sxt_OTy N -> cgv_anyOk T N" (induct 'cgv_anyOkEq 'cgv_anyOkNil `(!! cgv_anyOkCons ,@ok-names)))
		(theorem F cgv_otherAll ((T N class)) "sx_isList sxt_OTy N -> cgv_otherOk T N" (induct 'cgv_otherOkEq 'cgv_otherOkNil `(!! cgv_otherOkCons ,@ok-names)))
		(define (ranks-by all bool)
			`(Lmpd ,(mps `(!! cgv_countsAtC f d y ,(num 0) ,(num 0)) `(Lmpd cgv_typesMap ,all) '(iand (iand (La1i pZeroNat) (La1i pZeroNat)) (La1i cgr_tailAll)))
				(!! eximd f (exp (mpbid ,(congr 'congr_cgv_ranks same same same same same `(Dadd01 (Lsyl natvNat (Lsyl list_lenOf anl))) `(Dadd01 (Lsyl natvNat (Lsyl (ax_mp ,bool cg_countTy) anl)))) anr)))))
		(theorem F list_lenOf ((N class)) "sx_isList sxt_OTy N -> sx_isNat (list_len N)" '(sylc list_lenTy Lid (La1i sxt_OTySized)))
		(theorem F pub cgv_ranksAny ((N class) (bound f set)) "sx_isList sxt_OTy N -> E. f cgv_ranks cgr_isAny (yod_ty N) f mz mz (natv (list_len N)) (natv (cg_count sx_True N))" (ranks-by 'cgv_anyAll 'sx_isBool_True))
		(theorem F pub cgv_ranksOther ((N class) (bound f set)) "sx_isList sxt_OTy N -> E. f cgv_ranks cgr_notAny (yod_ty N) f mz mz (natv (list_len N)) (natv (cg_count sx_False N))" (ranks-by 'cgv_otherAll 'sx_isBool_False))
		))
