# The tree of words with a step more, and with the number of a word more
(define-library (frontend lisp reader proof grown)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source decide) F) frontend/lisp/source/decide:)
		(prefix (only (frontend lisp reader proof tree) F) frontend/lisp/reader/proof/tree:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/grown"))
		(import-unit F frontend/lisp/reader/proof/tree:F)
		(import-unit F frontend/lisp/source/decide:F)

		(define opaque '(lrt_below lrt_behind lrt_once lrt_sole lrt_words lrt_ways lrt_numbers lrt_kept lrt_blank lrt_slot lrt_digit lrt_part lrt_lacks))
		(theorem F lrtBlankSame ((M N R S I J class)) #"M = N /\ (R = S /\ I = J) -> (lrt_blank M R I <-> lrt_blank N S J)" (proof (by congr)))
		(theorem F lrtKeptSame ((M N R C I J K L class)) #"I = K /\ J = L -> (lrt_kept M N R C I J <-> lrt_kept M N R C K L)" (proof (by congr)))
		(define same '(same lnAddC lrtBlankSame lrtKeptSame lrtSlotC lrtAtC lrtLacksC lrtDigitC))
		(define (decided . more) `(:steps (by decide ,@opaque ,@more ,same)))
		(theorem F lrtLacksBehind ((W class) (w j l set)) #"(lrt_behind W /\ lrt_lacks W (pr w j)) /\ lrt_digit l -> lrt_lacks W (pr (pr w j) l)"
			`(mtand ,(snd 'anl) ,(open 'anr (list '(q1) (snd `(Lsyl lrtBehind (iand ,(fst (fst (up 2))) (iand anr (La1i (xSetP xSetS xSetS))))))))))
		(theorem F lrtLacksWords ((W Y class) (w j set)) #"lrt_words W Y /\ lrt_lacks W (pr w j) -> lrt_lacks Y (pr w j)"
			`(mtand anr ,(open 'anr (list '(q1) `(Lsyl lrtWords (iand ,(fst (up 2)) (iand anr (La1i (xSetP xSetS xSetS)))))))))

		(theorem F lrtKeptNumber ((M N R C I J X class) (k set))
			#"lrt_kept M N R C I J /\ ((pNat k /\ paLT k C) /\ lrt_slot M R k u4 X) -> (k = I /\ u4 = J) \/ lrt_slot N R k u4 X"
			`(Lsyl lrtKept (iand anl (iand (iand ,(fst 'anr) (La1i lrtNumberPart)) ,(snd 'anr)))))
		(theorem F lrtBlankNumber ((M R I class)) #"lrt_blank M R I -> lrt_slot M R I u4 mz" '(Lsyl lrtBlank (iand Lid (La1i lrtNumberPart))))

		# -- A step more
		(def F local lrtStep ((M N R C W Y D class) (w i j set)) wff
			(flat #"(lrt_tree M R C W Y D /\ ((pr w i e. W /\ lrt_digit j) /\ lrt_lacks W (pr w j))) /\
				(lrt_kept M N R C i j /\ (lrt_slot N R i j (lrt_at R C) /\ lrt_blank N R C))"))
		(define grown "lt_add W (pr (pr w j) c)")
		(define (step-text more out) (str "lrtStep M N R c W Y D w i j" more " -> " out))
		(theorem F lrtStepBelow ((M N R W Y D class) (w i j c v k set)) (step-text (str #" /\ pr v k e. " grown) "pNat k /\\ paLT k (ms c)")
			(decided '(through lrtBelow lrtAddOut) '(back lrtUp)))
		(theorem F lrtStepOnce ((M N R W Y D class) (w i j c v k l set)) (step-text (str #" /\ (pr v k e. " grown #" /\ pr v l e. " grown ")") "k = l")
			(decided '(through lrtOnce lrtAddOut lrtLacksNo)))
		(theorem F lrtStepSole ((M N R W Y D class) (w i j c u v k set)) (step-text (str #" /\ (pr u k e. " grown #" /\ pr v k e. " grown ")") "u = v")
			(decided '(through lrtSole lrtBelow lrtIrrefl lrtAddOut)))
		(theorem F lrtStepBehind ((M N R W Y D class) (w i j c v l k set)) (step-text (str #" /\ pr (pr v l) k e. " grown) (str #"lrt_digit l /\ lrt_has (" grown ") v"))
			(decided '(through lrtBehind lrtAddOut) '(back lrtAddIn)))
		(theorem F lrtStepWords ((M N R W Y D class) (w i j c v k set)) (step-text #" /\ pr v k e. Y" (str #"lrt_has (" grown ") v"))
			(decided '(through lrtWords) '(back lrtAddIn)))
		# the links of a step that was there, of the 1 that has the new link, and of the new one
		(define (way-text facts) (str facts " -> lrt_way N R (" grown ") v k l"))
		(theorem F lrtApart ((W class) (v w k i l j set))
			#"(lrt_sole W /\ ((pr v k e. W /\ lrt_part l) /\ (pr w i e. W /\ lrt_digit j))) /\ ~ pr v l = pr w j -> ~ (k = i /\ l = j)"
			`(mtand anr (sylc xPairEq (Lsyl lrtSole (iand ,(fst (fst (up 1)))
				(iand ,(fst (fst (snd (fst (up 1))))) (mpbird (Lsyl lnInC (iand (sylc xPairEq ,refl ,(fst 'anr)) ,refl)) ,(fst (snd (snd (fst (up 1))))))))) ,(snd 'anr))))
		(theorem F lrtWayOld ((M N R W class) (w i j c v k l set))
			(way-text (flat #"((lrt_kept M N R c i j /\ pr w i e. W) /\ (((pNat k /\ paLT k c) /\ lrt_part l) /\
				(~ (k = i /\ l = j) /\ ~ pr v l = pr w j))) /\ lrt_way M R W v k l"))
			(decided '(through lrtKept) '(back lrtAddIn lrtLacksMore)))
		(theorem F lrtWaySelf ((N R W class) (w j c v k l set)) (way-text #"lrt_slot N R k l (lrt_at R c) /\ pr v l = pr w j") (decided '(back lrtAddIn)))
		(theorem F lrtWayNew ((N R W class) (w j c v k l set))
			(way-text #"(lrt_blank N R k /\ lrt_part l) /\ (lrt_lacks W (pr v l) /\ ~ pr v l = pr w j)")
			(decided '(through lrtBlank) '(back lrtLacksMore)))
		(theorem F lrtStepWay ((M N R W Y D class) (w i j c v k l set))
			(step-text (str #" /\ ((pr v k e. " grown #" /\ lrt_digit l) /\ (pr v l = pr w j \/ ~ pr v l = pr w j))") (str "lrt_way N R (" grown ") v k l"))
			(decided '(through lrtWays lrtAddOut lrtBelow lrtOnce lrtSole lrtDigitPart lrtLacksNo lrtLacksBehind lrtApart lrtWayOld) '(back lrtWaySelf lrtWayNew)))
		# the numbers
		(theorem F lrtNumberOld ((M N R Y class) (i j c v k set))
			#"((lrt_kept M N R c i j /\ (pNat k /\ paLT k c)) /\ lrt_digit j) /\ lrt_number M R Y v k -> lrt_number N R Y v k"
			(decided '(through lrtKeptNumber lrtDigitPart)))
		(theorem F lrtNumberNew ((N R Y class) (v k set)) #"lrt_blank N R k /\ lrt_lacks Y v -> lrt_number N R Y v k" (decided '(through lrtBlankNumber)))
		(theorem F lrtStepNumber ((M N R W Y D class) (w i j c v k set)) (step-text (str #" /\ pr v k e. " grown) "lrt_number N R Y v k")
			(decided '(through lrtNumbers lrtAddOut lrtBelow lrtLacksWords lrtNumberOld) '(back lrtNumberNew)))
		(theorem F lrtStepRest ((M N R W Y D class) (w i j c set))
			(step-text "" (str #"((pNat R /\ ~ R = mz) /\ (pNat c /\ pNat D)) /\ (pr mz mz e. " grown #" /\ (lrt_below Y D /\ (lrt_once Y /\ lrt_sole Y)))"))
			(decided '(back lrtAddIn)))
		(theorem F pub lrt_moreSteps ((M N R W Y D class) (w i j c set))
			(str (flat #"(lrt_tree M R c W Y D /\ ((pr w i e. W /\ lrt_digit j) /\ lrt_lacks W (pr w j))) /\
				(lrt_kept M N R c i j /\ (lrt_slot N R i j (lrt_at R c) /\ lrt_blank N R c)) -> lrt_tree N R (ms c) (") grown ") Y D")
			`(iand (iand ,(fst (fst 'lrtStepRest)) (iand (Lsyl pSuccNat ,(fst (snd (fst 'lrtStepRest)))) ,(snd (snd (fst 'lrtStepRest))))) (iand
				(iand
					(iand ,(fst (snd 'lrtStepRest)) (iand
						(iand (!! iald v1 (!! iald k1 (exp lrtStepBelow))) (!! iald v1 (!! iald l1 (!! iald k1 (exp lrtStepBehind)))))
						(iand (!! iald v1 (!! iald k1 (!! iald l1 (exp lrtStepOnce)))) (!! iald u1 (!! iald v1 (!! iald k1 (exp lrtStepSole)))))))
					(iand (iand ,(fst (snd (snd 'lrtStepRest))) (!! iald v1 (!! iald k1 (exp lrtStepWords)))) ,(snd (snd (snd 'lrtStepRest)))))
				(iand
					(!! iald v1 (!! iald k1 (!! iald l1 (exp (Lsyl lrtStepWay (iand anl (iand anr (La1i em))))))))
					(!! iald v1 (!! iald k1 (exp lrtStepNumber)))))))

		# -- The number of a word more
		(def F local lrtGive ((M N R C W Y D class) (w i set)) wff
			(flat #"(lrt_tree M R C W Y D /\ (pr w i e. W /\ lrt_lacks Y w)) /\ (lrt_kept M N R C i u4 /\ lrt_slot N R i u4 (ms D))"))
		(define called "lt_add Y (pr w d)")
		(define (give-text more out) (str "lrtGive M N R C W Y d w i" more " -> " out))
		(theorem F lrtGiveBelow ((M N R C W Y class) (w i d v k set)) (give-text (str #" /\ pr v k e. " called) "pNat k /\\ paLT k (ms d)")
			(decided '(through lrtBelow lrtAddOut) '(back lrtUp)))
		(theorem F lrtGiveOnce ((M N R C W Y class) (w i d v k l set)) (give-text (str #" /\ (pr v k e. " called #" /\ pr v l e. " called ")") "k = l")
			(decided '(through lrtOnce lrtAddOut lrtLacksNo)))
		(theorem F lrtGiveSole ((M N R C W Y class) (w i d u v k set)) (give-text (str #" /\ (pr u k e. " called #" /\ pr v k e. " called ")") "u = v")
			(decided '(through lrtSole lrtBelow lrtIrrefl lrtAddOut)))
		(theorem F lrtGiveWords ((M N R C W Y class) (w i d v k set)) (give-text (str #" /\ pr v k e. " called) "lrt_has W v")
			(decided '(through lrtWords lrtAddOut)))
		(theorem F lrtGiveWay ((M N R C W Y class) (w i d v k l set)) (give-text #" /\ (pr v k e. W /\ lrt_digit l)" "lrt_way N R W v k l")
			(decided '(through lrtWays lrtBelow lrtKept lrtDigitPart)))
		(theorem F lrtApartWord ((W class) (v w k i set)) #"(lrt_sole W /\ (pr v k e. W /\ pr w i e. W)) /\ ~ v = w -> ~ k = i"
			`(mtand anr (Lsyl lrtSole (iand ,(fst (fst (up 1)))
				(iand ,(fst (snd (fst (up 1)))) (mpbird (Lsyl lnInC (iand (sylc xPairEq ,refl anr) ,refl)) ,(snd (snd (fst (up 1))))))))))
		(theorem F lrtNumberOther ((M N R C W Y class) (w i d v k set))
			(flat (str #"((lrt_kept M N R C i u4 /\ lrt_below Y d) /\ ((pr w i e. W /\ (pNat k /\ paLT k C)) /\ (~ k = i /\ ~ v = w))) /\ lrt_number M R Y v k ->
				lrt_number N R (" called ") v k"))
			(decided '(through lrtKeptNumber) '(back lrtAddIn lrtLacksWord)))
		(theorem F lrtNumberGiven ((N R Y class) (w d v k set)) (str #"lrt_slot N R k u4 (ms d) /\ v = w -> lrt_number N R (" called ") v k")
			(decided '(back lrtAddIn)))
		(theorem F lrtGiveNumber ((M N R C W Y class) (w i d v k set))
			(give-text #" /\ (pr v k e. W /\ (v = w \/ ~ v = w))" (str "lrt_number N R (" called ") v k"))
			(decided '(through lrtNumbers lrtBelow lrtOnce lrtApartWord lrtNumberOther) '(back lrtNumberGiven)))
		(theorem F lrtGiveRest ((M N R C W Y class) (w i d set))
			(give-text "" #"((pNat R /\ ~ R = mz) /\ (pNat C /\ pNat d)) /\ lrt_shape W C") (decided))
		(theorem F pub lrt_moreNumbers ((M N R C W Y class) (w i d set))
			(str (flat #"(lrt_tree M R C W Y d /\ (pr w i e. W /\ lrt_lacks Y w)) /\ (lrt_kept M N R C i u4 /\ lrt_slot N R i u4 (ms d)) ->
				lrt_tree N R C W (") called ") (ms d)")
			`(iand (iand ,(fst (fst 'lrtGiveRest)) (iand ,(fst (snd (fst 'lrtGiveRest))) (Lsyl pSuccNat ,(snd (snd (fst 'lrtGiveRest)))))) (iand
				(iand ,(snd 'lrtGiveRest) (iand
					(iand (!! iald v1 (!! iald k1 (exp lrtGiveBelow))) (!! iald v1 (!! iald k1 (exp lrtGiveWords))))
					(iand (!! iald v1 (!! iald k1 (!! iald l1 (exp lrtGiveOnce)))) (!! iald u1 (!! iald v1 (!! iald k1 (exp lrtGiveSole)))))))
				(iand
					(!! iald v1 (!! iald k1 (!! iald l1 (exp lrtGiveWay))))
					(!! iald v1 (!! iald k1 (exp (Lsyl lrtGiveNumber (iand anl (iand anr (La1i em)))))))))))

		# -- The same steps in another memory
		(define stays "lrt_tree M R c W Y D /\\ lrt_kept M N R c c mz")
		(theorem F lrtStaysWay ((M N R W Y D class) (c v k l set)) (str "(" stays #") /\ (pr v k e. W /\ lrt_digit l) -> lrt_way N R W v k l")
			(decided '(through lrtWays lrtBelow lrtKept lrtDigitPart lrtIrrefl)))
		(theorem F lrtStaysNumber ((M N R W Y D class) (c v k set)) (str "(" stays #") /\ pr v k e. W -> lrt_number N R Y v k")
			(decided '(through lrtNumbers lrtBelow lrtKeptNumber lrtIrrefl)))
		(theorem F lrtStaysRest ((M N R W Y D class) (c set)) (str stays #" -> ((pNat R /\ ~ R = mz) /\ (pNat c /\ pNat D)) /\ (lrt_shape W c /\ lrt_named W Y D)") (decided))
		(theorem F pub lrt_treeStays ((M N R W Y D class) (c set)) (str stays " -> lrt_tree N R c W Y D")
			`(iand ,(fst 'lrtStaysRest) (iand ,(snd 'lrtStaysRest)
				(iand (!! iald v1 (!! iald k1 (!! iald l1 (exp lrtStaysWay)))) (!! iald v1 (!! iald k1 (exp lrtStaysNumber)))))))

		# -- The root alone
		(define root "lt_add mz (pr mz mz)")
		(theorem F lrtNone ((X class)) #"X e. mz -> ~ mz = mz" '(sylc absurd (La1i lnNot0) Lid))
		(theorem F lrtNoneHas ((X class) (bound q set)) "lrt_lacks mz X" '(!! nexi q lnNot0))
		(theorem F lrtNoneLacks ((X class)) "lrt_lacks mz X" '(!! lrtNoneHas q1))
		(theorem F lrtRootLacks ((v l set)) (str "lrt_lacks (" root ") (pr v l)")
			`(ax_mp (iani lrtNoneLacks (xPairNe xSetS)) (!! lrtLacksNew q1 (xSetP xSetS xSetS) ,(num-set 0) ,(num-set 0))))
		(theorem F lrtRootIn ((v k set)) (str "pr v k e. " root #" -> v = mz /\ k = mz") (decided '(through lrtAddOut lrtNone)))
		(theorem F lrtRootBelow ((v k set)) (str "pr v k e. " root #" -> pNat k /\ paLT k u1")
			`(iand (mpbird (Lsyl lgNatC ,(snd 'lrtRootIn)) (La1i ,(nat 0))) (mpbird (Lsyl word_ltCongL ,(snd 'lrtRootIn)) (La1i ,(lt 0 1)))))
		(theorem F lrtRootOnce ((v k l set)) (str "pr v k e. " root #" /\ pr v l e. " root " -> k = l") (decided '(through lrtRootIn)))
		(theorem F lrtRootSole ((u v k set)) (str "pr u k e. " root #" /\ pr v k e. " root " -> u = v") (decided '(through lrtRootIn)))
		(theorem F lrtRootBehind ((v l k set)) (str "pr (pr v l) k e. " root #" -> lrt_digit l /\ lrt_has (" root ") v") (decided '(through lrtAddOut lrtNone)))
		(theorem F lrtRootWay ((M R class) (v k l set)) (str #"lrt_blank M R mz /\ (pr v k e. " root #" /\ lrt_digit l) -> lrt_way M R (" root ") v k l")
			(decided '(through lrtRootIn lrtBlank lrtDigitPart) '(back lrtRootLacks)))
		(theorem F lrtRootNumber ((M R class) (v k set)) (str #"lrt_blank M R mz /\ pr v k e. " root " -> lrt_number M R mz v k")
			(decided '(through lrtRootIn lrtBlankNumber) '(back lrtNoneLacks)))
		(define no '(sylc absurd (La1i lnNot0) Lid))
		(theorem F pub lrt_treeRoot ((M R class)) (str #"(pNat R /\ ~ R = mz) /\ lrt_blank M R mz -> lrt_tree M R u1 (" root ") mz mz")
			`(iand (iand anl (La1i (iani ,(nat 1) ,(nat 0)))) (iand
				(iand
					(iand (Lsyl lrtAddIn (iand (La1i (xSetP ,(num-set 0) ,(num-set 0))) (orrd ,refl))) (La1i (iani
						(iani (!! ax_gen v1 (!! ax_gen k1 lrtRootBelow)) (!! ax_gen v1 (!! ax_gen l1 (!! ax_gen k1 lrtRootBehind))))
						(iani (!! ax_gen v1 (!! ax_gen k1 (!! ax_gen l1 lrtRootOnce))) (!! ax_gen u1 (!! ax_gen v1 (!! ax_gen k1 lrtRootSole)))))))
					(La1i (iani
						(iani (!! ax_gen v1 (!! ax_gen k1 ,no)) (!! ax_gen v1 (!! ax_gen k1 ,no)))
						(iani (!! ax_gen v1 (!! ax_gen k1 (!! ax_gen l1 (Lsyl ,no anl)))) (!! ax_gen u1 (!! ax_gen v1 (!! ax_gen k1 (Lsyl ,no anl))))))))
				(iand
					(!! iald v1 (!! iald k1 (!! iald l1 (exp (Lsyl lrtRootWay (iand (Lsyl anr anl) anr))))))
					(!! iald v1 (!! iald k1 (exp (Lsyl lrtRootNumber (iand (Lsyl anr anl) anr)))))))))
))
