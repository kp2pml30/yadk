# A list of items has at most 1 number of bodies to end
(define-library (backend baseline proof onecount)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx text terms) open ex el-ex tr sym)
		(backend object proof tac)
		(only (backend baseline proof terms) str)
		(prefix (only (backend baseline proof weighings) F) backend/baseline/proof/weighings:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/onecount"))
		(import-unit F backend/baseline/proof/weighings:F)
		(import-unit F frontend/sx/text/unique:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define pair `(xSetP ,V ,V))
		(define (awaits r n) (str "blt_awaits blt_weights " r " " n))
		(define case-names '(f r a b k))

		# --An item has 1 pair of the bodies that it ends and begins, both numbers
		(theorem F bpo_single ((F P Q class) (bound i r x p set) (hF "xSet F") (hP "xSet P") (hQ "xSet Q")) #"pr F P e. blt_weights /\ pr F Q e. blt_weights -> P = Q"
			(let ((as-item (λ (h p) `(mpbid (Lsyl blt_pairInC ,(fst `(xInjD hF hP (xSetP ,pair ,V) ,V ,(on 'anr 'anl)))) ,p))))
				(named `(Lmpd (Lsyl (!! blt_weightsOut i r x p) anl) (Lcom12 ,(el-ex '(i r x p) `(Lcom12 (exp
					(Lsyl (blt_weightsOne ,V ,V ,V hP hQ) (iand ,(as-item 'hP (on 'anl 'anl)) ,(as-item 'hQ (on 'anl 'anr))))))))))))
		(theorem F bpo_begunNat ((F A B class) (hF "xSet F") (hA "xSet A") (hB "xSet B")) "pr F (pr A B) e. blt_weights -> pNat B"
			(let* ((p-is (snd `(xInjD hF (xSetP hA hB) (xSetP ,pair ,V) ,V ,(on 'anl 'anl))))
					(kind (λ (a b) `(exp (mpbird (Lsyl blt_natC ,(snd `(xInjD hA hB ,(num a) ,(num b) (mEqTrd ,p-is ,(on 'anr 'anr))))) (La1i ,(bkM-nat b)))))))
				(named `(Lsyl ,(el-ex '(i r x p) `(Lmpd anr (eord ,(kind 1 0) (eord ,(kind 0 1) ,(kind 0 0))))) (!! blt_weightsOut i r x p)))))

		# --The end of the list
		(theorem F bpo_zero ((m set) (bound f r a b k set)) (str (awaits "mz" "m") " -> m = mz")
			(named `(Lsyl (eori ,(snd `(xInjD ,(num 0) ,V ,(num 0) ,(num 0) Lid))
					,(el-ex case-names `(sylc absurd (La1i (xPairNe ,V)) ,(sym (fst `(xInjD ,(num 0) ,V ,pair blm_addSet anr))))))
				(Lsyl anr (Lsyl (!! blt_countsOut f r a b k) blt_countsAll)))))

		# --1 item more: what is said of the rest says it of the whole
		(define only-text (str "A. n (" (awaits "R" "n") " -> n = X)"))
		(define (only-one r n) (str "bpo_only " r " " n))
		(def F local bpo_only ((R X class) (dummy n set)) wff only-text)
		(theorem F bpo_onlyAll ((R X class) (bound n set)) (str "bpo_only R X -> " only-text) (named 'Lid))
		(theorem F bpo_onlyMade ((R X class) (bound n set)) (str only-text " -> bpo_only R X") (named 'Lid))
		(theorem F bpo_atC ((R N X class) (n set)) (str "n = N -> ((" (awaits "R" "n") " -> n = X) <-> (" (awaits "R" "N") " -> N = X))") (proof (by congr)))
		(theorem F bpo_oneAt ((R N X class) (bound n set) (hN "xSet N")) (str (only-one "R" "X") #" /\ " (awaits "R" "N") " -> N = X")
			(named `(Lmpd anr (!! opsUse n (La1i hN) (mpbid (Lsyl bpo_atC anr) (Lsyl (!! eal n) (Lsyl (!! bpo_onlyAll n) ,(on 'anl 'anl))))))))
		(theorem F bpo_cancel ((K J B class)) #"((pNat K /\ pNat J) /\ pNat B) /\ pAdd J B = pAdd K B -> J = K" (proof (by lia :cert ((0 1)))))
		(theorem F bpo_sumC ((K J A C class)) #"J = K /\ A = C -> pAdd J C = pAdd K A" (proof (by congr)))
		(define known (str "((" (only-one "r" "(pAdd k b)") #" /\ pr f (pr a b) e. blt_weights) /\ pNat k)"))
		(theorem F bpo_meet ((f r a b k m g t c d j set) (bound n set))
			(str known #" /\ (((" (awaits "t" "(pAdd j d)") #" /\ pr g (pr c d) e. blt_weights) /\ pNat j) /\ pr (pr f r) m = pr (pr g t) (pAdd j c)) -> m = pAdd k a")
			(let* ((all `(xInjD ,pair ,V ,pair blm_addSet ,(on 'anr 'anr)))
					(heads `(xInjD ,V ,V ,V ,V ,(fst all)))
					(weight `(mpbird (Lsyl blt_pairInC ,(fst heads)) ,(on 'anr 'anl 'anl 'anr)))
					(numbers `(xInjD ,V ,V ,V ,V (Lsyl (!! bpo_single i5 r5 x5 p5 ,V ,pair ,pair) (iand ,(on 'anl 'anl 'anr) ,weight))))
					(behind `(mpbird (Lsyl blt_awaitsC (iand ,(snd heads) (Lsyl blt_addC ,(snd numbers)))) ,(on 'anr 'anl 'anl 'anl)))
					(sum `(Lsyl (!! bpo_oneAt n blm_addSet) (iand ,(on 'anl 'anl 'anl) ,behind)))
					(j-is `(Lsyl bpo_cancel (iand (iand (iand ,(on 'anl 'anr) ,(on 'anr 'anl 'anr)) (Lsyl (bpo_begunNat ,V ,V ,V) ,(on 'anl 'anl 'anr))) ,sum))))
				(named `(mEqTrd ,(snd all) (Lsyl bpo_sumC (iand ,j-is ,(fst numbers)))))))
		(theorem F bpo_whole ((f r a b k m set) (bound n g t c d j set)) (str known #" /\ " (awaits "(pr f r)" "m") " -> m = pAdd k a")
			(named (open '(Lsyl anr (Lsyl (!! blt_countsOut g t c d j) (Lsyl blt_countsAll anr)))
				(list '() `(sylc absurd (La1i (xPairNe ,V)) ,(fst `(xInjD ,pair ,V ,(num 0) ,(num 0) anr))))
				(list '(g t c d j) '(Lsyl (!! bpo_meet n) (iand (Lsyl anl anl) anr))))))

		# --By induction, each pair of a list and its number with this
		(define (parted x r n) (str "(" x " = pr " r " " n " -> A. m (" (awaits r "m") " -> m = " n "))"))
		(define one-text (str "A. r A. n " (parted "X" "r" "n")))
		(def F local bpo_one ((X class) (dummy r n m set)) wff one-text)
		(theorem F bpo_oneAll ((X class) (bound r n m set)) (str "bpo_one X -> " one-text) (named 'Lid))
		(theorem F bpo_oneC ((X Y class)) "X = Y -> (bpo_one X <-> bpo_one Y)" (proof (by congr)))
		(theorem F bpo_partedC ((X R T N M class) (bound m set)) (str #"R = T /\ N = M -> (" (parted "X" "R" "N") " <-> " (parted "X" "T" "M") ")") (proof (by congr)))
		(theorem F bpo_oneOf ((R N class) (bound m set) (hR "xSet R") (hN "xSet N")) (str "bpo_one (pr R N) -> " (only-one "R" "N"))
			(named `(Lsyl (!! bpo_onlyMade m) (Lmpd ,same (!! opsUse r (La1i hR) (!! opsUse n (La1i hN) (mpbid (Lsyl (!! bpo_partedC m) (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (!! eal n) (Lsyl (!! eal r) (Lsyl (!! bpo_oneAll r n m) ,(up 2)))))))))))
		(define (alls p) `(!! iald r2 (!! iald n2 (exp (!! iald m2 (exp ,p))))))
		(theorem F bpo_awaitsC ((R T N class)) (str "R = T -> (" (awaits "R" "N") " <-> " (awaits "T" "N") ")") (proof (by congr)))
		# with the list and its number R N by EQ of the context, what SHOWN says of the count at R
		(define (as-listed r n eq shown)
			(let ((both `(xInjD ,V ,V ,r ,n ,eq)))
				`(mEqTrd (Lsyl ,shown (mpbid (Lsyl bpo_awaitsC ,(fst both)) anr)) ,(sym (snd both)))))
		(define listed-is (tr (sym (on 'anl 'anr)) (on 'anl 'anl)))
		(theorem F bpo_oneNone ((y set)) "y = pr mz mz -> bpo_one y"
			(named (alls (as-listed (num 0) (num 0) listed-is '(!! bpo_zero f5 r5 a5 b5 k5)))))
		(theorem F bpo_oneMore ((y f r a b k set))
			#"((bpo_one (pr r (pAdd k b)) /\ pr f (pr a b) e. blt_weights) /\ pNat k) /\ y = pr (pr f r) (pAdd k a) -> bpo_one y"
			(let* ((both `(xInjD ,V ,V ,pair blm_addSet ,(tr (sym (on 'anl 'anr)) (on 'anl 'anl 'anr)))) (all (on 'anl 'anl 'anl)))
				(named (alls `(mEqTrd (Lsyl (!! bpo_whole n6 g6 t6 c6 d6 j6) (iand
						(iand (iand (Lsyl (!! bpo_oneOf n6 ,V blm_addSet) ,(pth all 'anl 'anl)) ,(pth all 'anl 'anr)) ,(pth all 'anr))
						(mpbid (Lsyl bpo_awaitsC ,(fst both)) anr)))
					,(sym (snd both)))))))
		(theorem F bpo_oneRow ((i y set) (bound o v f r a b k set)) "blt_awaitsRow blt_weights i y -> A. o (o es. i -> o ec. {v | bpo_one v}) -> y ec. {v | bpo_one v}"
			(named `(exp (Lsyl sx_elAt (Lsyl (ax_mp ,V (!! sx_abI v w6 bpo_oneC)) ,(open 'anl
				(list '() '(Lsyl bpo_oneNone anr))
				(list case-names `(Lsyl bpo_oneMore (iand (iand (iand
					(Lsyl (!! sx_abE v w6 bpo_oneC) (Lmpd ,(on 'anr 'anl 'anl 'anl) (Lsyl (!! sxuSub o) ,(from 1 'anr)))) ,(on 'anr 'anl 'anl 'anr)) ,(on 'anr 'anl 'anr)) ,(on 'anr 'anr))))))))))
		(theorem F bpo_oneEach ((X class) (bound i y o v set)) "sx_ind (blt_awaitsRule blt_weights) X -> bpo_one X"
			(named '(Lsyl (!! sx_abE v w6 bpo_oneC) (!! sx_indInd2 i y o (Lcom12 (Lsyl (!! bpo_oneRow o v f5 r5 a5 b5 k5) (bi1i blt_awaitsAt)))))))
		(theorem F pub blt_awaitsOne ((R N M class) (hR "xSet R") (hN "xSet N") (hM "xSet M")) (str (awaits "R" "N") #" /\ " (awaits "R" "M") " -> M = N")
			(named '(Lsyl (!! bpo_oneAt n5 hM) (iand (Lsyl (!! bpo_oneOf n5 hR hN) (Lsyl (!! bpo_oneEach i5 y5 o5 v5) anl)) anr))))
	))
