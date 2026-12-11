# Transpiled once from R2.2-zf.3/sound/nat.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.3 sound nat)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.3 sound blocks) F) R2.2-zf.3/sound/blocks:))
	(export F)
	(begin
		(define F (unit "R2.2-zf.3/sound/nat"))
		(import-unit F R2.2-zf.3/sound/blocks:F)
		# Elements of naturals are naturals
		(def F local ws_ntHc ((dummy i n set)) class #"{n | finiteNat n /\ A. i (i es. n -> finiteNat i)}")
		(theorem F ws_ntHcAt ((t set) (bound i set))
			#"t ec. ws_ntHc <-> finiteNat t /\ A. i (i es. t -> finiteNat i)"
			(fresh '(!! mBeta x @ aneqd bFin (!! aleqd i @ imeq1d elemEq2))))
		(theorem F ws_ntHcInd () #"zIndC ws_ntHc"
			(fresh
				'(iani
					(!! ax_gen c @ Lsyl (bi2i ws_ntHcAt) @ iand finiteZero
						(!! iald i @ Lsyl absurd (!! eal i)))
					(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i ws_ntHcAt) @ iand
						(sylc finiteStep (Lsyl anl (Lsyl (bi1i ws_ntHcAt) anl)) anr)
						(!! iald i @ exp @ Lmpd (mpbid (Lsyl (!! eal i) (Lsyl anr anl)) anr) @ eord
							(exp @ Lmpd anr
								(Lsyl (!! eal i) (Lsyl anr (Lsyl (bi1i ws_ntHcAt) (Lsyl anl anll)))))
							(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i ws_ntHcAt) (Lsyl anl anll)))))))))
		(theorem F ws_ntFinEl ((i set) (bound n set)) #"finiteNat n -> i es. n -> finiteNat i"
			(fresh
				'(Lsyl (!! get i2 @ bi1d @ imeqd elemEq bFin)
					(Lsyl anr (Lsyl (bi1i ws_ntHcAt) (finiteInduction ws_ntHcInd))))))
		# A sum with a finite addend contains or equals the augend
		(def F local ws_ntLe ((a set) (dummy c d set)) class #"{d | A. c (zPlus a d c -> a es. c \/ a =s c)}")
		(theorem F ws_ntLeAt ((a t set) (bound c set))
			#"t ec. ws_ntLe a <-> A. c (zPlus a t c -> a es. c \/ a =s c)"
			(fresh '(!! mBeta x @ !! aleqd c @ imeq1d foldL)))
		(theorem F ws_ntLeInd ((a set)) #"zIndC (ws_ntLe a)"
			(fresh
				'(iani
					(!! ax_gen z @ Lsyl (bi2i ws_ntLeAt) @ !! iald c @ exp @ Lsyl orr @ Lsyl eqcom @ mpbid
						(Lsyl plusZero anl) anr)
					(!! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi2i ws_ntLeAt) @ !! iald c @ exp @ !! opsUse w
						(mpbid (Lsyl plusSucc anlr) anr) @ Lsyl orl @ mpbird (Lsyl succMember (Lsyl anr anr))
						@ Lmpd (Lsyl anl anr) @ Lsyl (!! eal w) @ Lsyl (bi1i ws_ntLeAt) (Lsyl anll anl)))))
		(theorem F ws_ntPlusLe ((bound a b c set)) #"finiteNat b -> zPlus a b c -> a es. c \/ a =s c"
			(fresh '(Lsyl (!! eal c) (Lsyl (bi1i ws_ntLeAt) (finiteInduction ws_ntLeInd)))))
		(theorem F ws_ntPlusFin ((bound a b c set))
			#"finiteNat b -> zPlus a b c -> finiteNat c -> finiteNat a"
			'(exp @ exp @ Lmpd (sylc ws_ntPlusLe anll anlr) @ eord (exp @ sylc ws_ntFinEl (Lsyl anr anl) anr)
				(exp @ mpbird (Lsyl bFin anr) (Lsyl anr anl))))
		(theorem F ws_ntMsBit ((A class) (x set)) #"x ec. ms A <-> x ec. A \/ x = A"
			(fresh '(!! mBeta y @ oreqd ws_elCong bEqSet1)))
		(theorem F ws_ntSetEq ((X Y class)) #"X = Y -> ws_isSet X -> ws_isSet Y"
			(fresh '(eximd @ Lcom12 Teqtr)))
		# A class whose successor is a set is a set
		(theorem F ws_ntMsSet ((A class) (a set)) #"a = ms A -> ws_isSet A"
			(fresh
				'(Lsyl contra @ exp @ sylc ws_ntSetEq
					(mEqTrd anl @ !! iald x @ ibid
						(exp @ Lmpd (Lsyl (bi1i ws_ntMsBit) anr) @ eord idd
							(exp @ sylc absurd (Lsyl anr anll) (sylc ws_ntSetEq anr (La1i ws_setSet))))
						(La1i @ Lsyl (bi2i ws_ntMsBit) orl)) (La1i ws_setSet))))
		(theorem F ws_ntMsNat ((A class) (bound a set)) #"a = ms A -> finiteNat a -> pNat A"
			(fresh
				'(exp @ Lmpd (Lsyl ws_ntMsSet anl) @ !! eximd k @ exp @ iand
					(sylc ws_ntFinEl anlr @ Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anll)
						(Lsyl (bi2i ws_ntMsBit) (Lsyl orr anr))) anr)))
		(theorem F pub ws_leNat ((A B class)) #"ws_le A B -> pNat B -> pNat A"
			(fresh
				'(exp @ !! opsUseNat n anr @ !! opsUse d (Lsyl anl anl) @ Lmpd
					(Lsyl (bi1i opsBit) @ mpbird (Lsyl bCEval anrr)
						(Lsyl (bi2i ws_ntMsBit) (Lsyl orr (Lsyl anr anlr)))) @ !! opsElim a @ !! opsElim b @
					!! opsElim c @ exp @ sylc ws_ntMsNat (Lsyl anll (Lsyl anl anr)) @ Lmpd
					(!! opsUseNat m (Lsyl pSuccNat (Lsyl anr an3l)) @ mpbird
						(Lsyl bFin
							(sylc labelUnique
								(anwl @ mEqTrd (opsAddPick (Lsyl anll (Lsyl anl anr)) (Lsyl anlr (Lsyl anl anr)) (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl)) (Lsyl anr (Lsyl anl anr))) (Lsyl anrr anl))
								(Lsyl anr anr))) (Lsyl anl anr)) @ sylc ws_ntPlusFin
					(mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl))
					(Lsyl anr (Lsyl anl anr)))))))
