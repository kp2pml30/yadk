# Transpiled once from R3.2.3/bk/ltWord.mm1 at e2fee3e7400c; this is the source
(define-library (backend amd64 block ltWord)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64 block ltCompare) F) backend/amd64/block/ltCompare:)
		(only (model amd64 mem sem) bkM-lt))
	(export F)
	(begin
		(define F (unit "backend/amd64/block/ltWord"))
		(import-unit F backend/amd64/block/ltCompare:F)
		# The exact witnesses delivered by SHR and SUB inversion, independent of any flags.
		(def F bk_half64 () class #"u8000000000000000")
		(def F bk_quot63 ((X Q T class)) wff
			#"(pNat Q /\ (pNat T /\ paLT T bk_half64)) /\ X = pAdd (pMul Q bk_half64) T")
		(theorem F bkU_half () #"word_mod64 = pAdd bk_half64 bk_half64"
			'mEqId)
		(theorem F bkU_halfPos () #"paLT mz bk_half64"
			(bkM-lt 0 9223372036854775808))
		(theorem F bkU_qTop ((G wff) (X Q T class) (w #"G -> x_word X") (div #"G -> bk_quot63 X Q T"))
			#"G -> bk_topBit bk_half64 X Q"
			'(bk_topQuot (La1i tu8000000000000000) (La1i bkU_halfPos) (Lsyl anl w)
				(mpbid (La1i (ordLtCongR bkU_half)) (Lsyl anr w)) (Lsyl anll div) (Lsyl anl (Lsyl anlr div))
				(Lsyl anr (Lsyl anlr div)) (Lsyl anr div)))
		(theorem F bkU_wrapRem ((G wff) (T R class) (nt #"G -> pNat T") (eq #"G -> a64_wrap T = R"))
			#"G -> paRem T word_mod64 R"
			'(!! opsUse r (Lsyl (word_remTotal word_mod64Nat word_m64Positive) nt) @ mpbid
				(Lsyl word_remCongR
					(mEqTrd (opsSym (Lsyl bkM_wrapEq (iand (Lsyl indNatCv anrl) anrr))) (anwl eq))) anrr))
		(theorem F bkU_subC
			((G wff) (X Y D class) (wx #"G -> x_word X") (wy #"G -> x_word Y") (wd #"G -> x_word D")
				(sub #"G -> a64_wrap (pAdd Y D) = a64_wrap X"))
			#"G -> (pAdd Y D = X \/ pAdd Y D = pAdd X word_mod64)"
			'(bkU_sumCases (La1i word_mod64Nat) (Lsyl anl wy) (Lsyl anl wd) (Lsyl anl wx) (Lsyl anr wy)
				(Lsyl anr wd)
				(bkU_wrapRem (sylc pAddNat (Lsyl anl wy) (Lsyl anl wd))
					(mEqTrd sub (sylc bkM_wrapId (Lsyl anl wx) (Lsyl anr wx))))))
		(theorem F pub bk_ltEqArm
			((G wff) (X Y D A B Q I J T class) (wx #"G -> x_word X") (wy #"G -> x_word Y")
				(wd #"G -> x_word D") (sub #"G -> a64_wrap (pAdd Y D) = a64_wrap X")
				(a #"G -> bk_quot63 X A I") (b #"G -> bk_quot63 Y B J") (q #"G -> bk_quot63 D Q T")
				(same #"G -> A = B"))
			#"G -> bk_ltResult X Y Q"
			'(bkU_same (sylc pMulNat (Lsyl anll a) (La1i tu8000000000000000)) (Lsyl anl (Lsyl anlr a))
				(Lsyl anl (Lsyl anlr b)) (La1i tu8000000000000000) (Lsyl anl wd) (La1i word_mod64Nat)
				(La1i bkU_half) (Lsyl anr (Lsyl anlr a)) (Lsyl anr (Lsyl anlr b)) (Lsyl anr wd) (Lsyl anr a)
				(mEqTrd (Lsyl anr b) (Lsyl Taddeq1 (Lsyl Tmuleq1 (opsSym same)))) (bkU_subC wx wy wd sub)
				(bkU_qTop wd q)))
		(theorem F pub bk_ltNeArm
			((G wff) (X Y A B I J class) (wx #"G -> x_word X") (wy #"G -> x_word Y")
				(a #"G -> bk_quot63 X A I") (b #"G -> bk_quot63 Y B J") (ne #"G -> ~ A = B"))
			#"G -> bk_ltResult X Y B"
			'(bkU_different (Lsyl anl wx) (Lsyl anl wy) (La1i tu8000000000000000) (bkU_qTop wx a)
				(bkU_qTop wy b) ne))))
