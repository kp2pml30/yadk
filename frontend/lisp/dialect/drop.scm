# A list without its first N, by the last step of its derivation
(define-library (frontend lisp dialect drop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source once) grows)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (frontend lisp dialect machine) F) frontend/lisp/dialect/machine:)
		(prefix (only (frontend lisp source once) F) frontend/lisp/source/once:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/dialect/drop"))
		(import-unit F frontend/lisp/dialect/machine:F)
		(import-unit F frontend/lisp/source/once:F)
		(import-unit F logic/word/lia:F)

		# A sum is a set, as in model/wasm/extended/sound/calls.scm
		(theorem F ldrFinAt ((n v set) (bound a b set)) #"iterEdge n v (relationClass a b (finiteNat a)) <-> finiteNat n" '(relationAt @ a1d opsFiniteEq))
		(theorem F ldrPlusFin ((a b c set)) #"zPlus a b c -> finiteNat b"
			'(Lsyl (bi1i (!! ldrFinAt d1 d2)) @ ax_mp
				(iani (!! ax_gen e @ Lsyl (bi2i ldrFinAt) finiteZero)
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
						(bi2i ldrFinAt) @ sylc finiteStep (Lsyl (bi1i ldrFinAt) anll) anlr))
				foldInduction))
		(theorem F ldrSetC ((A B class)) #"A = B -> (xSet A <-> xSet B)" (proof (by congr)))
		(theorem F ldrAddSet ((A B class)) #"xSet (pAdd A B)"
			'(cases
				(!! eex a @ !! eex b @ !! eex c @ Lsyl iex @ opsAddPick anll anlr (Lsyl ldrPlusFin anr) anr)
				(mpbird
					(Lsyl ldrSetC @ Lsyl (bi2i df_cleq) @ !! iald i @ ibid
						(syl5
							(Lsyl (eximi @ eximi @ eximi anl) (bi1i @ !! mBeta d1 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq))
							absurd)
						(La1i @ Lsyl (ax_mp tru (Lcom12 absurd)) (bi1i mEmptyBit)))
					(La1i (ws_natSet pZeroNat)))))

		(theorem F ldrDropC ((A B I J S T class)) #"A = B /\ (I = J /\ S = T) -> (ll_drop A I S <-> ll_drop B J T)" (proof (by congr)))
		(def F local ldrStep ((i y set) (dummy v a j t set)) wff
			#"E. a y = pr a (pr mz a) \/ E. v E. a E. j E. t (pr a (pr j t) e. i /\ y = pr (lm_pair v a) (pr (pAdd j u1) t))")
		(theorem F ldrStepC ((i y j x set)) #"i = j /\ y = x -> (ldrStep i y <-> ldrStep j x)" (proof (by congr)))
		(theorem F ldrStepAt ((i y set)) #"iterEdge i y ll_dropRule <-> ldrStep i y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt i1 y1 @ exp @ Lsyl ldrStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F ldrAddSetOf ((A B class) (ha #"xSet A") (hb #"xSet B")) #"xSet (pAdd A B)" 'ldrAddSet)
		(theorem F ldrMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ ldrStep r y -> ldrStep s y" (proof (by decide (sets ldrAddSetOf))))
		(theorem F ldrMono () #"sx_mono ll_dropRule" (grows 'ldrStepAt 'ldrMore))

		(def F local ldrNat ((T class) (dummy a n t set)) wff #"A. a A. n A. t (T = pr a (pr n t) -> pNat n)")
		(def F local ldrNatAt ((T A N S class)) wff #"T = pr A (pr N S) -> pNat N")
		(theorem F ldrNatAtC ((T A N S B M U class)) #"A = B /\ (N = M /\ S = U) -> (ldrNatAt T A N S <-> ldrNatAt T B M U)" (proof (by congr)))
		(theorem F ldrNatC ((T S class)) #"T = S -> (ldrNat T <-> ldrNat S)" (proof (by congr)))
		(def F local ldrNats ((dummy t set)) class #"{t | ldrNat t}")
		(theorem F ldrNatIn ((y set)) #"ldrNat y -> y ec. ldrNats" '(bi2i (ax_mp mEqId (!! indBeta t ldrNatC))))
		(theorem F ldrNatOf ((T class) (bound a n t set)) #"T e. ldrNats -> ldrNatAt T a n t"
			'(Lsyl (!! eal t) (Lsyl (!! eal n) (Lsyl (!! eal a) (!! sx_abE t1 v ldrNatC)))))
		(theorem F ldrNatOne ((a n t set)) #"pr a (pr n t) e. ldrNats -> pNat n"
			`(!! opsUse a1 (La1i xSetS) (!! opsUse n1 (La1i xSetS) (!! opsUse t1 (La1i xSetS)
				(Lmpd ,refl (mpbid (Lsyl ldrNatAtC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl (!! ldrNatOf a1 n1 t1) ,(up 3))))))))
		(theorem F ldrNatStep ((i y a n t set) (bound z set)) #"(A. z (z es. i -> z ec. ldrNats) /\ ldrStep i y) /\ y = pr a (pr n t) -> pNat n"
			(proof (by decide (through ldrNatOne) (sets ldrAddSetOf))))
		(theorem F pub ll_dropNat ((a n t set)) #"ll_drop a n t -> pNat n"
			`(Lsyl ldrNatOne (!! sx_indInd2 i y z (exp (Lsyl ldrNatIn (!! iald a1 (!! iald n1 (!! iald t1 (exp
				(Lsyl (!! ldrNatStep z) (iand (iand ,(fst 'anl) (Lsyl (bi1i ldrStepAt) ,(snd 'anl))) anr)))))))))))

		(theorem F ldrNatUnder ((a n t set)) #"pr a (pr n t) e. sxuOf ll_dropRule -> pNat n" '(Lsyl ll_dropNat sxuOfAt))
		(def F local ldrLast ((A N T class) (dummy v b j set)) wff
			#"(N = mz /\ T = A) \/ E. v E. b E. j ((ll_drop b j T /\ pNat j) /\ (A = lm_pair v b /\ N = pAdd j u1))")
		(theorem F ldrLastC ((A N M T class)) #"N = M -> (ldrLast A N T <-> ldrLast A M T)" (proof (by congr)))
		(theorem F ldrLastStep ((i y a n t set) (bound z set)) #"(A. z (z es. i -> z ec. sxuOf ll_dropRule) /\ ldrStep i y) /\ y = pr a (pr n t) -> ldrLast a n t"
			(proof (by decide (through ldrNatUnder) (sets ldrAddSetOf))))
		(theorem F ldrLastOf ((a t set) (N class) (h #"xSet N")) #"ll_drop a N t -> ldrLast a N t"
			`(!! opsUse n (La1i h) (mpbid (Lsyl ldrLastC anr)
				(Lsyl (!! sxuInv y i z1 ldrMono (Lsyl (!! ldrLastStep z1) (anim1 (anim2 (bi1i ldrStepAt)))))
					(mpbird (Lsyl ldrDropC (iand ,refl (iand anr ,refl))) anl)))))
		(theorem F ldrNoNum ((J class)) #"pNat J -> ~ mz = pAdd J u1" (proof (by lia)))
		(theorem F ldrSameNum ((I J class)) #"(pNat I /\ pNat J) /\ ms I = pAdd J u1 -> J = I" (proof (by lia :cert ((0 -1)))))
		(theorem F pub ll_dropZero ((a t set)) #"ll_drop a mz t -> t = a"
			(open `(ldrLastOf ,(tset 0))
				(list '() (snd 'anr))
				(list '(v1 b1 j1) `(sylc absurd (Lsyl ldrNoNum ,(snd (fst 'anr))) ,(snd (snd 'anr))))))
		(def F local ldrRest ((A N T class) (dummy v b set)) wff #"E. v E. b (A = lm_pair v b /\ ll_drop b N T)")
		(theorem F ldrRestE ((A N T class) (bound v b set)) #"ldrRest A N T -> E. v E. b (A = lm_pair v b /\ ll_drop b N T)" 'Lid)
		(theorem F ldrRestOf ((a n t set)) #"pNat n /\ ll_drop a (ms n) t -> ldrRest a n t"
			(open '(Lsyl (ldrLastOf smMsSet) anr)
				(list '() `(sylc absurd (Lsyl pPeano1 ,(fst 'anl)) ,(fst 'anr)))
				(list '(v b j) (ex '(v b) `(iand ,(fst (snd 'anr))
					(mpbid (Lsyl ldrDropC (iand ,refl (iand (Lsyl ldrSameNum (iand (iand ,(fst 'anl) ,(snd (fst 'anr))) ,(snd (snd 'anr)))) ,refl)))
						,(fst (fst 'anr))))))))
		(theorem F pub ll_dropMore ((a n t set) (bound v b set)) #"pNat n /\ ll_drop a (ms n) t -> E. v E. b (a = lm_pair v b /\ ll_drop b n t)" '(Lsyl (!! ldrRestE v b) ldrRestOf))
		))
