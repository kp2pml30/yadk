# Transpiled once from R3.1.3/fg/hz.mm1 at 53d8059; this is the source
(define-library (R3.1.3 fg hz)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fe memFacts) F) R3.1.3/fe/memFacts:))
	(export F)
	(begin
		(define F (unit "R3.1.3/fg/hz"))
		(import-unit F R3.1.3/fe/memFacts:F)
		(def F local fgh_fin ((dummy i n set)) class #"{n | finiteNat n /\ A. i (i es. n -> finiteNat i)}")
		(theorem F fgh_finAt ((t set) (bound i set))
			#"t ec. fgh_fin <-> finiteNat t /\ A. i (i es. t -> finiteNat i)"
			(fresh '(!! mBeta x @ aneqd bFin (!! aleqd i @ imeq1d elemEq2))))
		(theorem F fgh_finInd () #"zIndC fgh_fin"
			(fresh
				'(iani
					(!! ax_gen c @ Lsyl (bi2i fgh_finAt) @ iand finiteZero
						(!! iald i @ Lsyl absurd (!! eal i)))
					(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i fgh_finAt) @ iand
						(sylc finiteStep (Lsyl anl (Lsyl (bi1i fgh_finAt) anl)) anr)
						(!! iald i @ exp @ Lmpd (mpbid (Lsyl (!! eal i) (Lsyl anr anl)) anr) @ eord
							(exp @ Lmpd anr
								(Lsyl (!! eal i) (Lsyl anr (Lsyl (bi1i fgh_finAt) (Lsyl anl anll)))))
							(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i fgh_finAt) (Lsyl anl anll)))))))))
		(theorem F fgh_finEl ((i set) (bound n set)) #"finiteNat n -> i es. n -> finiteNat i"
			(fresh
				'(Lsyl (!! get i2 @ bi1d @ imeqd elemEq bFin)
					(Lsyl anr (Lsyl (bi1i fgh_finAt) (finiteInduction fgh_finInd))))))
		(def F local fgh_le ((a set) (dummy c d set)) class #"{d | A. c (zPlus a d c -> a es. c \/ a =s c)}")
		(theorem F fgh_leAt ((a t set) (bound c set))
			#"t ec. fgh_le a <-> A. c (zPlus a t c -> a es. c \/ a =s c)"
			(fresh '(!! mBeta x @ !! aleqd c @ imeq1d foldL)))
		(theorem F fgh_leInd ((a set)) #"zIndC (fgh_le a)"
			(fresh
				'(iani
					(!! ax_gen z @ Lsyl (bi2i fgh_leAt) @ !! iald c @ exp @ Lsyl orr @ Lsyl eqcom @ mpbid
						(Lsyl plusZero anl) anr)
					(!! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi2i fgh_leAt) @ !! iald c @ exp @ !! opsUse w
						(mpbid (Lsyl plusSucc anlr) anr) @ Lsyl orl @ mpbird (Lsyl succMember (Lsyl anr anr))
						@ Lmpd (Lsyl anl anr) @ Lsyl (!! eal w) @ Lsyl (bi1i fgh_leAt) (Lsyl anll anl)))))
		(theorem F fgh_plusLe ((bound a b c set)) #"finiteNat b -> zPlus a b c -> a es. c \/ a =s c"
			(fresh '(Lsyl (!! eal c) (Lsyl (bi1i fgh_leAt) (finiteInduction fgh_leInd)))))
		(theorem F fgh_plusFin ((bound a b c set)) #"finiteNat b -> zPlus a b c -> finiteNat c -> finiteNat a"
			'(exp @ exp @ Lmpd (sylc fgh_plusLe anll anlr) @ eord (exp @ sylc fgh_finEl (Lsyl anr anl) anr)
				(exp @ mpbird (Lsyl bFin anr) (Lsyl anr anl))))
		(theorem F fgh_msBit ((A class) (x set)) #"x ec. ms A <-> x ec. A \/ x = A"
			(fresh '(!! mBeta y @ oreqd ws_elCong bEqSet1)))
		(theorem F fgh_setEq ((X Y class)) #"X = Y -> ws_isSet X -> ws_isSet Y"
			(fresh '(eximd @ Lcom12 Teqtr)))
		(theorem F fgh_msSet ((A class) (a set)) #"a = ms A -> ws_isSet A"
			(fresh
				'(Lsyl contra @ exp @ sylc fgh_setEq
					(mEqTrd anl @ !! iald x @ ibid
						(exp @ Lmpd (Lsyl (bi1i fgh_msBit) anr) @ eord idd
							(exp @ sylc absurd (Lsyl anr anll) (sylc fgh_setEq anr (La1i ws_setSet))))
						(La1i @ Lsyl (bi2i fgh_msBit) orl)) (La1i ws_setSet))))
		(theorem F fgh_msNat ((A class) (bound a set)) #"a = ms A -> finiteNat a -> pNat A"
			(fresh
				'(exp @ Lmpd (Lsyl fgh_msSet anl) @ !! eximd k @ exp @ iand
					(sylc fgh_finEl anlr @ Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anll)
						(Lsyl (bi2i fgh_msBit) (Lsyl orr anr))) anr)))
		(theorem F fgh_leNat ((A B class)) #"ws_le A B -> pNat B -> pNat A"
			(fresh
				'(exp @ !! opsUseNat n anr @ !! opsUse d (Lsyl anl anl) @ Lmpd
					(Lsyl (bi1i opsBit) @ mpbird (Lsyl bCEval anrr)
						(Lsyl (bi2i fgh_msBit) (Lsyl orr (Lsyl anr anlr)))) @ !! opsElim a @ !! opsElim b @ !!
					opsElim c @ exp @ sylc fgh_msNat (Lsyl anll (Lsyl anl anr)) @ Lmpd
					(!! opsUseNat m (Lsyl pSuccNat (Lsyl anr an3l)) @ mpbird
						(Lsyl bFin
							(sylc labelUnique
								(anwl @ mEqTrd (opsAddPick (Lsyl anll (Lsyl anl anr)) (Lsyl anlr (Lsyl anl anr)) (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl)) (Lsyl anr (Lsyl anl anr))) (Lsyl anrr anl))
								(Lsyl anr anr))) (Lsyl anl anr)) @ sylc fgh_plusFin
					(mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl))
					(Lsyl anr (Lsyl anl anr)))))
		# The page count of a valid module is a number
		(theorem F pub fg_pagesNat ((M class)) #"ws_valid M -> pNat (ws_pages M)"
			(fresh '(sylc fgh_leNat (Lsyl anr an3l) (La1i tu10000))))
		# The heap size literal of a valid module is its memory size
		(theorem F pub fg_hzMem ((M class)) #"ws_valid M -> fe_hz M = ws_memSize M"
			'(Lsyl anl @ sylc fe_hzLe Lid fg_pagesNat))))
