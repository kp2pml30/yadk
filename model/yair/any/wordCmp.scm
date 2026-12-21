# Transpiled once from R2.3.4/yair/wordCmp.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any wordCmp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any irCat) F) model/yair/any/irCat:)
		(prefix (only (model yair word-model laws laws) F) model/yair/word-model/laws/laws:))
	(export F)
	(begin
		(define F (unit "model/yair/any/wordCmp"))
		(import-unit F model/yair/any/irCat:F)
		(import-unit F model/yair/word-model/laws/laws:F)
		(theorem F word_tcFin ((A class) (x set)) #"x = A -> pNat A -> finiteNat x"
			'(exp @ !! opsUseNat n anr @ mpbid
				(Lsyl bFin @ Lsyl (bi1i mSetEq) @ mEqTrd anrr (opsSym (anwl anl))) anrl))
		(theorem F word_tcBit ((L class) (x set) (n #"pNat L") (b #"paLT L word_mod1"))
			#"wNum word_V c1 L x <-> x = L"
			'(ibii (sylbi word_Num1 anr)
				(sylibr word_Num1 @ iand (iand (mpi n word_tcFin) (mpbird (Lsyl word_ltCongL Lid) (La1i b)))
					Lid)))
		(theorem F word_tcLtEx ((bound x set) (P wff)) #"E. x (P /\ x = c1 \/ ~ P /\ x = cz)"
			'(cases (Lmpd (La1i word_tag1Set) @ !! eximd x @ exp @ orld @ iand anl anr)
				(Lmpd (La1i word_tag0Set) @ !! eximd x @ exp @ orrd @ iand anl anr)))
		# `ltu64` in the word model: the result is the number 1 when `a < b` unsigned, else 0
		(theorem F pub word_ltuVal ((f q b a w x set))
			#"f = ir_fLtu64 -> q = ir_l3 b a w -> (ir_opR word_V f q x <-> (wLt word_V c64 a b /\ x = c1 \/ ~ wLt word_V c64 a b /\ x = cz))"
			'(exp @ bitrd (Lsyl anr @ sylc ir_semLtu64 anl anr)
				(La1i @ oreqi (aneq2i @ word_tcBit word_tag1Nat word_bound1w1)
					(aneq2i @ word_tcBit word_tag0Nat word_bound0w1))))
		# `ltu64` in the word model yields a 1-bit word
		(theorem F pub word_ltuW ((f q b a w x set))
			#"f = ir_fLtu64 -> q = ir_l3 b a w -> ir_opR word_V f q x -> wW word_V c1 x"
			'(exp @ exp @ sylibr word_W1 @ Lsyl
				(eori (Lsyl (sylbi word_Num1 anl) anr) (Lsyl (sylbi word_Num1 anl) anr)) @ mpbid
				(Lsyl anr @ sylc ir_semLtu64 anll anlr) anr))
		# `ltu64` in the word model has a result on any two 64-bit words
		(theorem F pub word_ltuTotal ((bound x set) (f q b a w set))
			#"f = ir_fLtu64 -> q = ir_l3 b a w -> wW word_V c64 a -> wW word_V c64 b -> E. x ir_opR word_V f q x"
			'(exp @ exp @ exp @ Lmpd (La1i word_tcLtEx) @ !! eximd x @ exp @ mpbird
				(anwl @ sylc word_ltuVal an3l anllr) anr))
		(theorem F word_tcEmpty ((k set)) #"k = cz -> zEmpty k"
			'(!! opsUseZero e @ mpbird
				(Lsyl emptyArg @ Lsyl (bi1i mSetEq) @ mEqTrd anl (opsSym @ Lsyl mZeroBridge anr)) anr))
		(theorem F word_tcFwd ((bound k set) (a x set))
			#"E. k (wNum word_V c64 cz k /\ wByte word_V c64 a k x) -> wW word_V c64 a /\ wW word_V c8 x /\ paRem a word_mod8 x"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(eex @ iand
					(iand (sylibr word_W64 @ Lsyl anl @ Lsyl (bi1i word_Byte64) anr)
						(sylibr word_W8 @ iand (Lsyl anlr @ Lsyl anr @ Lsyl (bi1i word_Byte64) anr)
							(Lsyl anl @ Lmpd (Lsyl anr @ Lsyl anr @ Lsyl (bi1i word_Byte64) anr) @ eord
								(La1i anr)
								(exp @ sylc absurd (Lsyl anl anr) (anwl @ Lsyl word_tcEmpty @ Lsyl anr @ Lsyl (bi1i word_Num64) anl)))))
					(Lmpd (Lsyl anr @ Lsyl anr @ Lsyl (bi1i word_Byte64) anr) @ eord (La1i anr)
						(exp @ sylc absurd (Lsyl anl anr)
							(anwl @ Lsyl word_tcEmpty @ Lsyl anr @ Lsyl (bi1i word_Num64) anl))))))
		(theorem F word_tcBwd ((bound k set) (a x set))
			#"wW word_V c64 a /\ wW word_V c8 x /\ paRem a word_mod8 x -> E. k (wNum word_V c64 cz k /\ wByte word_V c64 a k x)"
			(with-dummies (aux1 aux2)
				'(Lmpd (La1i emptySet) @ !! eximd k @ exp @ iand
					(sylibr word_Num64 @ iand
						(iand (Lsyl finiteZero anr)
							(mpbird (Lsyl word_ltCongL @ Lsyl mZeroBridge anr) (La1i word_m64Positive)))
						(Lsyl mZeroBridge anr))
					(sylibr word_Byte64 @ iand (Lsyl (bi1i word_W64) @ Lsyl anll anl)
						(iand
							(iand
								(iand (Lsyl anl @ Lsyl (bi1i word_W64) @ Lsyl anll anl) (Lsyl finiteZero anr))
								(Lsyl anl @ Lsyl (bi1i word_W8) @ Lsyl anlr anl))
							(orld @ iand anr (Lsyl anr anl)))))))
		(theorem F word_tcM8Pos () #"paLT mz word_mod8"
			'(ax_mp word_bound2w8 @ ax_mp word_bound0w1 @ ax_mp pZeroNat ordTrans))
		# `trunc8` in the word model: the result is the 64-bit input reduced modulo 256
		(theorem F pub word_truncVal ((f q a w x set))
			#"f = ir_fTrunc8 -> q = ir_l2 a w -> (ir_opR word_V f q x <-> wW word_V c64 a /\ wW word_V c8 x /\ paRem a word_mod8 x)"
			'(exp @ bitrd (Lsyl anr @ sylc ir_semTrunc8 anl anr) (La1i @ ibii (!! word_tcFwd aux1) word_tcBwd)))
		# `trunc8` in the word model yields an 8-bit word
		(theorem F pub word_truncW ((f q a w x set))
			#"f = ir_fTrunc8 -> q = ir_l2 a w -> ir_opR word_V f q x -> wW word_V c8 x"
			'(exp @ exp @ Lsyl anlr @ mpbid (sylc word_truncVal anll anlr) anr))
		# `trunc8` in the word model has a result on any 64-bit word
		(theorem F pub word_truncTotal ((bound x set) (f q a w set))
			#"f = ir_fTrunc8 -> q = ir_l2 a w -> wW word_V c64 a -> E. x ir_opR word_V f q x"
			'(exp @ exp @ Lmpd
				(Lsyl (ax_mp word_tcM8Pos @ ax_mp word_mod8Nat word_remTotal) @ word_belowNat @ Lsyl
					(bi1i word_W64) anr) @ !! eximd x @ exp @ mpbird (anwl @ sylc word_truncVal anll anlr)
				(iand (iand (anwl anr) (sylibr word_W8 @ iand anrl (Lsyl anl anrr))) anrr)))
		(theorem F word_tcTwoNat () #"pNat (ms (ms mz))"
			'(pSuccNat @ pSuccNat pZeroNat))
		(theorem F word_tcOneTwo () #"paLT (ms mz) (ms (ms mz))"
			'(ordLtSuccSelf @ pSuccNat pZeroNat))
		(theorem F word_tcOdd () #"paRem (Tb1 u80) (ms (ms mz)) (ms mz)"
			'(iani word_tcOneTwo @ ax_mp tru @ word_quoI (La1i tu80) @ La1i @ Teqtr
				(Taddeq1 @ Tmulcom tu80 word_tcTwoNat) (Tb1mul21 tu80)))
		(theorem F word_tcEven () #"paRem word_mod64 (ms (ms mz)) mz"
			'(iani (ordTrans pZeroNat (ordLtSuccSelf pZeroNat) word_tcOneTwo) @ ax_mp tru @ word_quoI
				(La1i tu8000000000000000) @ La1i @ Teqtr
				(Taddeq1 @ Teqtr (Tmulcom tu8000000000000000 word_tcTwoNat) (Tb0mul21 tu8000000000000000))
				(Tadd02 @ Tb0Nat tu8000000000000000)))
		(theorem F word_tc257 () #"paLT (Tb1 u80) word_mod64"
			'(eori
				(ax_mp
					(mt
						(Lsyl (word_remUnique word_tcTwoNat pZeroNat (pSuccNat pZeroNat) word_tcEven)
							(mpbii word_tcOdd word_remCongT)) word_width0Ne1) absurd) Lid
				(ordSuccBound word_mod8Nat word_bound256w64)))
		(theorem F word_tcOneNat () #"pNat (Tb1 mz)"
			'(pSuccNat @ Tb0Nat pZeroNat))
		(theorem F word_tcOneLt () #"paLT (Tb1 mz) word_mod8"
			'(mpbir (word_ltCongL Tb10) (ordTrans (pSuccNat pZeroNat) word_bound1w1 word_bound2w8)))
		(theorem F word_tc257Rem () #"paRem (Tb1 u80) word_mod8 (Tb1 mz)"
			'(iani word_tcOneLt @ ax_mp tru @ word_quoI (La1i @ pSuccNat pZeroNat) @ La1i @ Teqtr
				(Taddeq1 @ Tmul11 word_mod8Nat) (Teqtr (Taddeq2 Tb10) (Tadd12 word_mod8Nat))))
		# `trunc8 257 = 1` in the word model
		(theorem F pub word_trunc257 ((f q a w x set))
			#"f = ir_fTrunc8 -> q = ir_l2 a w -> a = Tb1 u80 -> (ir_opR word_V f q x <-> x = Tb1 mz)"
			'(exp @ exp @ bitrd (sylc word_truncVal anll anlr) @ ibida
				(word_uniqueD (La1i word_mod8Nat) (word_belowNat @ Lsyl (bi1i word_W8) @ Lsyl anlr anr)
					(La1i word_tcOneNat) (Lsyl anr anr)
					(mpbird (Lsyl word_remCongT @ anwl anr) (La1i word_tc257Rem)))
				(iand
					(iand
						(sylibr word_W64 @ iand (sylc word_tcFin (anwl anr) (La1i @ pSuccNat @ Tb0Nat tu80))
							(mpbird (Lsyl word_ltCongL @ anwl anr) (La1i word_tc257)))
						(sylibr word_W8 @ iand (sylc word_tcFin anr (La1i word_tcOneNat))
							(mpbird (Lsyl word_ltCongL anr) (La1i word_tcOneLt))))
					(mpbird (bitrd (Lsyl word_remCongT @ anwl anr) (Lsyl word_remCongR anr))
						(La1i word_tc257Rem)))))))
