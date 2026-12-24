# What is below a natural is a natural
(define-library (backend amd64-baseline proof below)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair base) F) model/yair/base:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:)
		(prefix (only (logic word order order) F) logic/word/order/order:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/below"))
		(import-unit F model/yair/base:F)
		(import-unit F model/yair/bottom/example:F)
		(import-unit F logic/word/order/order:F)

		# -- The members of a finite number are finite

		(def F local abj_fin ((dummy i n set)) class #"{n | finiteNat n /\ A. i (i es. n -> finiteNat i)}")
		(theorem F abj_finAt ((t set) (bound i set)) #"t ec. abj_fin <-> finiteNat t /\ A. i (i es. t -> finiteNat i)"
			'(!! mBeta x @ aneqd bFin (!! aleqd i @ imeq1d elemEq2)))
		(theorem F abj_finInd () "zIndC abj_fin"
			'(iani
				(!! ax_gen c @ Lsyl (bi2i abj_finAt) @ iand finiteZero
					(!! iald i @ Lsyl absurd (!! eal i)))
				(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i abj_finAt) @ iand
					(sylc finiteStep (Lsyl anl (Lsyl (bi1i (!! abj_finAt aux1)) anl)) anr)
					(!! iald i @ exp @ Lmpd (mpbid (Lsyl (!! eal i) (Lsyl anr anl)) anr) @ eord
						(exp @ Lmpd anr
							(Lsyl (!! eal i) (Lsyl anr (Lsyl (bi1i abj_finAt) (Lsyl anl anll)))))
						(exp @ mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl (bi1i (!! abj_finAt aux2)) (Lsyl anl anll))))))))
		(theorem F abj_finEl ((i set) (bound n set)) "finiteNat n -> i es. n -> finiteNat i"
			'(Lsyl (!! get i2 @ bi1d @ imeqd elemEq bFin) (Lsyl anr (Lsyl (bi1i abj_finAt) (finiteInduction abj_finInd)))))

		# -- A summand is a member of the sum or the sum

		(def F local abj_part ((a set) (dummy c d set)) class #"{d | A. c (zPlus a d c -> a es. c \/ a =s c)}")
		(theorem F abj_partAt ((a t set) (bound c set)) #"t ec. abj_part a <-> A. c (zPlus a t c -> a es. c \/ a =s c)"
			'(!! mBeta x @ !! aleqd c @ imeq1d foldL))
		(theorem F abj_partInd ((a set)) "zIndC (abj_part a)"
			'(iani
				(!! ax_gen z @ Lsyl (bi2i abj_partAt) @ !! iald c @ exp @ Lsyl orr @ Lsyl eqcom @ mpbid
					(Lsyl plusZero anl) anr)
				(!! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi2i abj_partAt) @ !! iald c @ exp @ !! opsUse w
					(mpbid (Lsyl plusSucc anlr) anr) @ Lsyl orl @ mpbird (Lsyl succMember (Lsyl anr anr))
					@ Lmpd (Lsyl anl anr) @ Lsyl (!! eal w) @ Lsyl (bi1i abj_partAt) (Lsyl anll anl))))
		(theorem F abj_partOf ((bound a b c set)) #"finiteNat b -> zPlus a b c -> a es. c \/ a =s c"
			'(Lsyl (!! eal c) (Lsyl (bi1i abj_partAt) (finiteInduction abj_partInd))))
		(theorem F abj_partFin ((bound a b c set)) "finiteNat b -> zPlus a b c -> finiteNat c -> finiteNat a"
			'(exp @ exp @ Lmpd (sylc abj_partOf anll anlr) @ eord (exp @ sylc abj_finEl (Lsyl anr anl) anr)
				(exp @ mpbird (Lsyl bFin anr) (Lsyl anr anl))))

		# -- What has a finite successor is a natural

		(theorem F abj_sucBit ((A class) (x set)) #"x ec. ms A <-> x ec. A \/ x = A" '(!! mBeta y @ oreqd clCong bEqSet1))
		(theorem F abj_setOf ((X Y class)) "X = Y -> xSet X -> xSet Y" '(!! eximd aux1 @ Lcom12 Teqtr))
		(theorem F abj_sucSet ((A class) (a set)) "a = ms A -> xSet A"
			'(Lsyl contra @ exp @ sylc abj_setOf
				(mEqTrd anl @ !! iald x @ ibid
					(exp @ Lmpd (Lsyl (bi1i abj_sucBit) anr) @ eord idd
						(exp @ sylc absurd (Lsyl anr anll) (sylc abj_setOf anr (La1i xSetS))))
					(La1i @ Lsyl (bi2i abj_sucBit) orl)) (La1i xSetS)))
		(theorem F abj_sucNat ((A class) (bound a set)) "a = ms A -> finiteNat a -> pNat A"
			'(exp @ Lmpd (Lsyl abj_sucSet anl) @ !! eximd k @ exp @ iand
				(sylc abj_finEl anlr @ Lsyl (bi1i mMember) @ mpbird (Lsyl bCEval anll)
					(Lsyl (bi2i abj_sucBit) (Lsyl orr anr))) anr))

		(theorem F pub abj_belowNat ((A B class)) "paLT A (ms B) -> pNat B -> pNat A"
			'(exp @ !! opsUseNat n anr @ !! opsUse d (Lsyl anl anl) @ Lmpd
				(Lsyl (bi1i opsBit) @ mpbird (Lsyl bCEval anrr)
					(Lsyl (bi2i abj_sucBit) (Lsyl orr (Lsyl anr anlr)))) @ !! opsElim a @ !! opsElim b @ !!
				opsElim c @ exp @ sylc abj_sucNat (Lsyl anll (Lsyl anl anr)) @ Lmpd
				(!! opsUseNat m (Lsyl pSuccNat (Lsyl anr an3l)) @ mpbird
					(Lsyl bFin
						(sylc labelUnique
							(anwl @ mEqTrd (opsAddPick (Lsyl anll (Lsyl anl anr)) (Lsyl anlr (Lsyl anl anr)) (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl)) (Lsyl anr (Lsyl anl anr))) (Lsyl anrr anl))
							(Lsyl anr anr))) (Lsyl anl anr)) @ sylc abj_partFin
				(mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anrl anl))
				(Lsyl anr (Lsyl anl anr))))
))
