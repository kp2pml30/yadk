# The tree of words: which steps it has, what lies there in memory, and the numbers of the words
(define-library (frontend lisp reader proof tree)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source steps) wits)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push builds) F) frontend/lisp/push/builds:)
		(prefix (only (backend amd64-bootstrap proof mem) F) backend/amd64-bootstrap/proof/mem:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/tree"))
		(import-unit F frontend/lisp/push/builds:F)
		(import-unit F backend/amd64-bootstrap/proof/mem:F)

		# -- The memory of the steps
		(def F lrt_at ((R I class)) class #"pAdd R (pMul (Tb0 (Tb0 (Tb0 (Tb1 u2)))) I)")
		(def F lrt_slot ((M R I J X class)) wff #"mem_raw_loadRel M (pAdd (lrt_at R I) (pMul u8 J)) u8 X")
		(def F lrt_part ((J class)) wff #"pNat J /\ paLT J (Tb1 u2)")
		(def F lrt_digit ((J class)) wff #"pNat J /\ paLT J u4")
		(def F lrt_kept ((M N R C I J class) (dummy k l x set)) wff
			(flat #"A. k A. l A. x (((pNat k /\ paLT k C) /\ lrt_part l) /\ lrt_slot M R k l x -> (k = I /\ l = J) \/ lrt_slot N R k l x)"))
		(def F lrt_blank ((M R I class) (dummy l set)) wff #"A. l (lrt_part l -> lrt_slot M R I l mz)")

		(theorem F lrtNatSet ((A class)) #"pNat A -> xSet A" '(!! eximi a anr))
		(theorem F lrtSlotC ((M N R S I J K L X Y class))
			#"M = N /\ (R = S /\ (I = J /\ (K = L /\ X = Y))) -> (lrt_slot M R I K X <-> lrt_slot N S J L Y)" (proof (by congr)))
		(theorem F lrtAtC ((R S I J class)) #"R = S /\ I = J -> lrt_at R I = lrt_at S J" (proof (by congr)))
		(theorem F lrtLoadNat ((M A X class)) #"mem_raw_loadRel M A u8 X -> pNat X" '(Lsyl anl (Lsyl anr (Lsyl anl anr))))
		(theorem F lrtSlotNat ((M R I J X class)) #"lrt_slot M R I J X -> pNat X" 'lrtLoadNat)
		(theorem F lrtSlotOne ((M R I J X Y class)) #"lrt_slot M R I J X /\ lrt_slot M R I J Y -> X = Y" '(imp abp_loadUniq))
		(def F local lrtKeptOne ((M N R C I J K L X class)) wff
			#"((pNat K /\ paLT K C) /\ lrt_part L) /\ lrt_slot M R K L X -> (K = I /\ L = J) \/ lrt_slot N R K L X")
		(theorem F lrtKeptOneC ((M N R C I J K L X S T Y class))
			#"K = S /\ (L = T /\ X = Y) -> (lrtKeptOne M N R C I J K L X <-> lrtKeptOne M N R C I J S T Y)" (proof (by congr)))
		(theorem F lrtKeptAt ((M N R C I J class) (k l x set)) #"lrt_kept M N R C I J -> lrtKeptOne M N R C I J k l x"
			(use-all '(k1 l1 x1) '(k l x) 'lrtKeptOneC))
		(theorem F lrtPartSet ((J class)) #"lrt_part J -> xSet J" '(Lsyl lrtNatSet anl))
		(theorem F lrtKept ((M N R C I J L X class) (k set))
			#"lrt_kept M N R C I J /\ (((pNat k /\ paLT k C) /\ lrt_part L) /\ lrt_slot M R k L X) -> (k = I /\ L = J) \/ lrt_slot N R k L X"
			`(!! opsUse x (Lsyl lrtNatSet (Lsyl lrtSlotNat ,(snd 'anr)))
				(!! opsUse l (Lsyl lrtPartSet ,(down (snd (fst 'anr))))
					(Lmpd ,(downs 2 'anr) (mpbid (Lsyl lrtKeptOneC (iand ,refl (iand anr ,(down 'anr)))) (Lsyl lrtKeptAt ,(up 3)))))))
		(theorem F lrtBlankC ((M R I K L class)) #"K = L -> ((lrt_part K -> lrt_slot M R I K mz) <-> (lrt_part L -> lrt_slot M R I L mz))" (proof (by congr)))
		(theorem F lrtBlankAt ((M R I class) (l set)) #"lrt_blank M R I -> lrt_part l -> lrt_slot M R I l mz" (use-all '(l1) '(l) 'lrtBlankC))
		(theorem F lrtBlank ((M R I L class)) #"lrt_blank M R I /\ lrt_part L -> lrt_slot M R I L mz"
			`(!! opsUse l (Lsyl lrtPartSet anr) (Lmpd ,(down 'anr) (mpbid (Lsyl lrtBlankC anr) (Lsyl lrtBlankAt ,(up 2))))))
		(theorem F lrtAtNot0 ((R I class)) #"(pNat R /\ ~ R = mz) /\ pNat I -> ~ lrt_at R I = mz"
			(proof
				(p #"(pNat R /\ ~ R = mz) /\ pNat I -> paLT mz R" (sylc ordNonzero anll anlr))
				(by lia :cert (gt ((0 1))))))
		(theorem F lrtDigitOf((J class)) #"pNat J /\ paLT J u4 -> (pNat J /\ paLT J (Tb1 u2)) /\ ~ J = u4"
			(proof (by lia :cert ((#false ((0 1))) (lt ((0 1)))))))
		(theorem F lrtDigitPart ((J class)) #"lrt_digit J -> lrt_part J /\ ~ J = u4" 'lrtDigitOf)
		(theorem F lrtNumberPart () #"lrt_part u4" `(ax_mp tru (iand (La1i ,(nat 4)) (La1i ,(lt 4 5)))))

		# -- Maps
		(theorem F lrtAddAt ((T N X class)) #"xSet X -> (X e. lt_add T N <-> X e. T \/ X = N)"
			`(!! opsUse x Lid (bitrd (Lsyl lnInC (iand ,(sym 'anr) ,refl)) (bitrd (La1i (lnAddAt xSetS)) (oreqd (Lsyl lnInC (iand anr ,refl)) (Lsyl Teqeq1 anr))))))
		(theorem F lrtAddIn ((T N X class)) #"xSet X /\ (X e. T \/ X = N) -> X e. lt_add T N" '(mpbird (Lsyl lrtAddAt anl) anr))
		(theorem F lrtAddOut ((T N X class)) #"X e. lt_add T N /\ xSet X -> X e. T \/ X = N" '(mpbid (Lsyl lrtAddAt anr) anl))
		(def F lrt_has ((W X class) (dummy q set)) wff #"E. q pr X q e. W")
		(def F lrt_lacks ((W X class)) wff #"~ lrt_has W X")
		(def F lrt_below ((W C class) (dummy w i set)) wff #"A. w A. i (pr w i e. W -> pNat i /\ paLT i C)")
		(def F lrt_once ((W class) (dummy w i k set)) wff #"A. w A. i A. k (pr w i e. W /\ pr w k e. W -> i = k)")
		(def F lrt_sole ((W class) (dummy v w i set)) wff #"A. v A. w A. i (pr v i e. W /\ pr w i e. W -> v = w)")
		(def F lrt_behind ((W class) (dummy w j q set)) wff #"A. w A. j A. q (pr (pr w j) q e. W -> lrt_digit j /\ lrt_has W w)")
		(def F lrt_words ((W Y class) (dummy w k set)) wff #"A. w A. k (pr w k e. Y -> lrt_has W w)")
		(theorem F lrtHasC ((W V X Y class)) #"W = V /\ X = Y -> (lrt_has W X <-> lrt_has V Y)" (proof (by congr)))
		(theorem F lrtLacksC ((W V X Y class)) #"W = V /\ X = Y -> (lrt_lacks W X <-> lrt_lacks V Y)" (proof (by congr)))
		(theorem F lrtHasOf ((W X class) (bound q set)) #"pr X q e. W -> lrt_has W X" '(!! iex q))
		# a proof of anything, as an equation that does not hold
		(theorem F lrtLacksNo ((W X class) (q set)) #"lrt_lacks W X /\ pr X q e. W -> ~ mz = mz"
			`(sylc absurd anl ,(wits '((q1 xSetS)) `(Lsyl (!! lrtHasOf q1) (mpbird (Lsyl lnInC (iand (sylc xPairEq ,refl anr) ,refl)) (Lsyl anr anl))))))
		(theorem F lrtLacksNew ((W V C X class) (bound q set) (hx #"xSet X") (hv #"xSet V") (hc #"xSet C"))
			#"lrt_lacks W X /\ ~ X = V -> lrt_lacks (lt_add W (pr V C)) X"
			`(mtand anl ,(open 'anr (list '(q)
				(cases* '(Lsyl lrtAddOut (iand anr (La1i (xSetP hx xSetS)))) '(Lsyl (!! iex q) anr) `(sylc absurd ,(snd (up 3)) ,(fst '(xInjD hx xSetS hv hc anr))))))))
		(theorem F lrtLacksMore ((W class) (v l w j c set))
			#"lrt_lacks W (pr v l) /\ ~ pr v l = pr w j -> lrt_lacks (lt_add W (pr (pr w j) c)) (pr v l)" '(!! lrtLacksNew q1 (xSetP xSetS xSetS) (xSetP xSetS xSetS) xSetS))
		(theorem F lrtLacksWord ((W class) (v w c set)) #"lrt_lacks W v /\ ~ v = w -> lrt_lacks (lt_add W (pr w c)) v" '(!! lrtLacksNew q1 xSetS xSetS xSetS))
		(theorem F lrtBelowC((W C A B S T class))
			#"A = S /\ B = T -> ((pr A B e. W -> pNat B /\ paLT B C) <-> (pr S T e. W -> pNat T /\ paLT T C))" (proof (by congr)))
		(theorem F lrtOnceC ((W A B D S T U class))
			#"A = S /\ (B = T /\ D = U) -> ((pr A B e. W /\ pr A D e. W -> B = D) <-> (pr S T e. W /\ pr S U e. W -> T = U))" (proof (by congr)))
		(theorem F lrtSoleC ((W A B D S T U class))
			#"A = S /\ (B = T /\ D = U) -> ((pr A D e. W /\ pr B D e. W -> A = B) <-> (pr S U e. W /\ pr T U e. W -> S = T))" (proof (by congr)))
		(theorem F lrtBehindC ((W A B D S T U class))
			#"A = S /\ (B = T /\ D = U) -> ((pr (pr A B) D e. W -> lrt_digit B /\ lrt_has W A) <-> (pr (pr S T) U e. W -> lrt_digit T /\ lrt_has W S))"
			(proof (by congr)))
		(theorem F lrtWordsC ((W Y A B S T class)) #"A = S /\ B = T -> ((pr A B e. Y -> lrt_has W A) <-> (pr S T e. Y -> lrt_has W S))" (proof (by congr)))
		(theorem F lrtBelowSet ((W C class) (w i set)) #"lrt_below W C -> pr w i e. W -> pNat i /\ paLT i C" (use-all '(w1 i1) '(w i) 'lrtBelowC))
		(theorem F lrtOnceSet ((W class) (w i k set)) #"lrt_once W -> pr w i e. W /\ pr w k e. W -> i = k" (use-all '(w1 i1 k1) '(w i k) 'lrtOnceC))
		(theorem F lrtSole ((W class) (v w i set)) #"lrt_sole W /\ (pr v i e. W /\ pr w i e. W) -> v = w"
			`(imp ,(use-all '(v1 w1 i1) '(v w i) 'lrtSoleC)))
		(theorem F lrtBehindSet ((W class) (w j q set)) #"lrt_behind W -> pr (pr w j) q e. W -> lrt_digit j /\ lrt_has W w" (use-all '(w1 j1 q1) '(w j q) 'lrtBehindC))
		(theorem F lrtWordsSet ((W Y class) (w k set)) #"lrt_words W Y -> pr w k e. Y -> lrt_has W w" (use-all '(w1 k1) '(w k) 'lrtWordsC))
		# the same for a word that is a class
		(define (at-word given congr others)
			`(!! opsUse v ,(snd 'anr) (Lmpd ,(fst (at 2 1)) (mpbid (Lsyl ,congr (iand anr ,others)) (Lsyl ,given ,(up 2))))))
		(theorem F lrtBelow ((W C V class) (i set)) #"lrt_below W C /\ (pr V i e. W /\ xSet V) -> pNat i /\ paLT i C"
			(at-word 'lrtBelowSet 'lrtBelowC refl))
		(theorem F lrtOnce ((W V class) (i k set)) #"lrt_once W /\ ((pr V i e. W /\ pr V k e. W) /\ xSet V) -> i = k"
			(at-word 'lrtOnceSet 'lrtOnceC `(iand ,refl ,refl)))
		(theorem F lrtBehind ((W V class) (j q set)) #"lrt_behind W /\ (pr (pr V j) q e. W /\ xSet V) -> lrt_digit j /\ lrt_has W V"
			(at-word 'lrtBehindSet 'lrtBehindC `(iand ,refl ,refl)))
		(theorem F lrtWords ((W Y V class) (k set)) #"lrt_words W Y /\ (pr V k e. Y /\ xSet V) -> lrt_has W V" (at-word 'lrtWordsSet 'lrtWordsC refl))
		(theorem F lrtDigitC ((J K class)) #"J = K -> (lrt_digit J <-> lrt_digit K)" (proof (by congr)))
		(theorem F lrtIrrefl ((C class)) #"paLT C C /\ pNat C -> ~ C = C" `(sylc absurd (Lsyl ordIrrefl anr) anl))
		(theorem F lrtUp((A C class)) #"(pNat A /\ pNat C) /\ (A = C \/ paLT A C) -> paLT A (ms C)" (proof (by lia :cert ((0 1)))))

		# -- What lies in memory for the steps
		(def F lrt_way ((M R W V I J class) (dummy q set)) wff
			(flat #"E. q (lrt_slot M R I J (lrt_at R q) /\ pr (pr V J) q e. W) \/ (lrt_slot M R I J mz /\ lrt_lacks W (pr V J))"))
		(def F lrt_ways ((M R W class) (dummy w i j set)) wff #"A. w A. i A. j (pr w i e. W /\ lrt_digit j -> lrt_way M R W w i j)")
		(def F lrt_number ((M R Y V I class) (dummy k set)) wff
			(flat #"E. k (lrt_slot M R I u4 (ms k) /\ pr V k e. Y) \/ (lrt_slot M R I u4 mz /\ lrt_lacks Y V)"))
		(def F lrt_numbers ((M R W Y class) (dummy w i set)) wff #"A. w A. i (pr w i e. W -> lrt_number M R Y w i)")
		(theorem F lrtWayC ((M R W A B D S T U class)) #"A = S /\ (B = T /\ D = U) -> (lrt_way M R W A B D <-> lrt_way M R W S T U)" (proof (by congr)))
		(theorem F lrtWaysC ((M R W A B D S T U class))
			#"A = S /\ (B = T /\ D = U) -> ((pr A B e. W /\ lrt_digit D -> lrt_way M R W A B D) <-> (pr S T e. W /\ lrt_digit U -> lrt_way M R W S T U))"
			(proof (by congr)))
		(theorem F lrtNumbersC ((M R W Y A B S T class))
			#"A = S /\ B = T -> ((pr A B e. W -> lrt_number M R Y A B) <-> (pr S T e. W -> lrt_number M R Y S T))" (proof (by congr)))
		(theorem F lrtWays ((M R W class) (w i j set)) #"lrt_ways M R W /\ (pr w i e. W /\ lrt_digit j) -> lrt_way M R W w i j"
			`(imp ,(use-all '(w1 i1 j1) '(w i j) 'lrtWaysC)))
		(theorem F lrtNumbers ((M R W Y class) (w i set)) #"lrt_numbers M R W Y /\ pr w i e. W -> lrt_number M R Y w i"
			`(imp ,(use-all '(w1 i1) '(w i) 'lrtNumbersC)))

		(theorem F lrtNumNot0 ((Y V K class)) #"pr V K e. Y /\ pNat K -> ~ ms K = mz" '(Lsyl pPeano1 anr))
		(theorem F lrtLinkNot0((M R W V K class)) #"(lrt_ways M R W /\ pr V K e. W) /\ ((pNat R /\ ~ R = mz) /\ pNat K) -> ~ lrt_at R K = mz" '(Lsyl lrtAtNot0 anr))

		# -- The tree
		(def F lrt_shape ((W C class)) wff #"pr mz mz e. W /\ ((lrt_below W C /\ lrt_behind W) /\ (lrt_once W /\ lrt_sole W))")
		(def F lrt_named ((W Y D class)) wff #"(lrt_below Y D /\ lrt_words W Y) /\ (lrt_once Y /\ lrt_sole Y)")
		(def F lrt_tree ((M R C W Y D class)) wff
			(flat #"((pNat R /\ ~ R = mz) /\ (pNat C /\ pNat D)) /\ ((lrt_shape W C /\ lrt_named W Y D) /\ (lrt_ways M R W /\ lrt_numbers M R W Y))"))

		# along a link: there is none, or it leads to a step
		(def F lrt_step ((R W V X class) (dummy q set)) wff #"E. q (X = lrt_at R q /\ pr V q e. W)")
		(theorem F pub lrt_along ((M R C W Y D X class) (w i j set))
			(flat #"(lrt_tree M R C W Y D /\ (pr w i e. W /\ lrt_digit j)) /\ lrt_slot M R i j X ->
				(X = mz /\ lrt_lacks W (pr w j)) \/ (~ X = mz /\ lrt_step R W (pr w j) X)")
			(proof (by decide lrt_below lrt_behind lrt_once lrt_sole lrt_words lrt_ways lrt_numbers lrt_slot lrt_digit lrt_lacks
				(through lrtWays lrtSlotOne lrtLinkNot0 lrtBelow) (same lrtSlotC lrtAtC lrtLacksC))))
		# reading a number
		(def F lrt_numbered ((Y V X class) (dummy k set)) wff #"E. k (X = ms k /\ pr V k e. Y)")
		(theorem F pub lrt_reading ((M R C W Y D X class) (w i set))
			(flat #"(lrt_tree M R C W Y D /\ pr w i e. W) /\ lrt_slot M R i u4 X -> (X = mz /\ lrt_lacks Y w) \/ (~ X = mz /\ lrt_numbered Y w X)")
			(proof (by decide lrt_below lrt_behind lrt_once lrt_sole lrt_words lrt_ways lrt_numbers lrt_slot lrt_digit lrt_lacks
				(through lrtNumbers lrtSlotOne lrtNumNot0 lrtBelow) (same lrtSlotC lrtLacksC))))
))
