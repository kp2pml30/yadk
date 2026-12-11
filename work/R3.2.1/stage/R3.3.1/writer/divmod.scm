# Transpiled once from R3.2.1/stage/R3.3.1/writer/divmod.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R3.3.1 writer divmod)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R2.1.1 loader loader) F) R3.2.1/stage/R2.1.1/loader/loader:)
		(prefix (only (R3.2.1 stage R2.1.1 cpu decode) F) R3.2.1/stage/R2.1.1/cpu/decode:)
		(prefix (only (R1.2.1 bytes closure) F) R1.2.1/bytes/closure:)
		(prefix (only (R1.2.1 literals helpers) F) R1.2.1/literals/helpers:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R3.3.1/writer/divmod"))
		(import-unit F R3.2.1/stage/R2.1.1/loader/loader:F)
		(import-unit F R3.2.1/stage/R2.1.1/cpu/decode:F)
		(import-unit F R1.2.1/bytes/closure:F)
		(import-unit F R1.2.1/literals/helpers:F)
		# Low octet and the rest of a natural: X = wr_lo X + 256 * wr_hi X
		(def F wr_lo ((X class) (dummy r set)) class #"pThe (pAb r (paRem X word_mod8 r))")
		(def F wr_hi ((X class) (dummy q set)) class #"pThe (pAb q (x_digit (wr_lo X) q = X))")
		(theorem F wrLe_pos () #"paLT mz word_mod8"
			'(ax_mp tru (word_posFromBound (La1i word_mod1Nat) (La1i word_bound2w8))))
		(theorem F wrLe_radix ((G wff) (A class) (a #"G -> pNat A")) #"G -> pNat (pMul word_mod8 A)"
			'(sylc pMulNat (La1i word_mod8Nat) a))
		(theorem F wrLe_cancelD
			((G wff) (A B X class) (na #"G -> pNat A") (nb #"G -> pNat B") (nx #"G -> pNat X")
				(e #"G -> pAdd X A = pAdd X B"))
			#"G -> A = B"
			'(Lmpd e @ Lmpd nx @ sylc word_cancel na nb))
		# 256 k = 0 forces k = 0, since 256 + 256 d = 256 (d + 1) is never 0
		(theorem F wrLe_zeroMul ((G wff) (K class) (nk #"G -> pNat K") (e #"G -> pMul word_mod8 K = mz"))
			#"G -> K = mz"
			(fresh
				'(casesd idd @ exp @ !! opsUse d (sylc ordNonzero (anwl nk) anr) @ word_noUp (La1i pZeroNat)
					(wrLe_radix (Lsyl bNatCv anrl)) (La1i wrLe_pos) @ mEqTrd
					(Daddcom (La1i word_mod8Nat) (wrLe_radix (Lsyl bNatCv anrl))) @ mEqTrd
					(opsSym (DmulS2 (La1i word_mod8Nat) (Lsyl bNatCv anrl))) @ mEqTrd
					(Tmuleq2d @ mEqTrd (Lsyl Tsuceq (opsSym (Dadd01 (Lsyl bNatCv anrl)))) @ mEqTrd
						(opsSym (DaddS1 (La1i pZeroNat) (Lsyl bNatCv anrl))) anrr) (anwll e))))
		(theorem F wrLe_mulLe
			((G wff) (A B class) (nb #"G -> pNat B") (le #"G -> word_le B A")
				(e #"G -> pMul word_mod8 A = pMul word_mod8 B"))
			#"G -> A = B"
			(fresh
				'(!! opsUse k le @ mEqTrd (opsSym anrr) @ mEqTrd
					(Lsyl Taddeq2 @ wrLe_zeroMul (Lsyl bNatCv anrl) @ wrLe_cancelD
						(wrLe_radix (Lsyl bNatCv anrl)) (La1i pZeroNat) (wrLe_radix (anwl nb)) @ mEqTrd
						(opsSym (Dmuladd (La1i word_mod8Nat) (anwl nb) (Lsyl bNatCv anrl))) @ mEqTrd
						(Tmuleq2d anrr) @ mEqTrd (anwl e) (opsSym (Dadd02 (wrLe_radix (anwl nb)))))
					(Dadd02 (anwl nb)))))
		(theorem F wrLe_mulCancel
			((G wff) (A B class) (na #"G -> pNat A") (nb #"G -> pNat B")
				(e #"G -> pMul word_mod8 A = pMul word_mod8 B"))
			#"G -> A = B"
			'(Lmpd (sylc word_compare na nb) @ eord (exp @ wrLe_mulLe (anwl nb) anr (anwl e))
				(exp @ opsSym @ wrLe_mulLe (anwl na) (word_ltLe (anwl na) anr) (opsSym (anwl e)))))
		(theorem F wrLe_quoD
			((G wff) (L A B X class) (nl #"G -> pNat L") (na #"G -> pNat A") (nb #"G -> pNat B")
				(ea #"G -> x_digit L A = X") (eb #"G -> x_digit L B = X"))
			#"G -> A = B"
			'(wrLe_mulCancel na nb @ wrLe_cancelD (wrLe_radix na) (wrLe_radix nb) nl (mEqTrd ea (opsSym eb))))
		(theorem F wrLe_loAt ((X class) (y set) (bound r set))
			#"finiteNat y -> (pEl y (pAb r (paRem X word_mod8 r)) <-> paRem X word_mod8 y)"
			'(syl5bb (bitr bElCv (!! mBeta r @ aneqd bFin (Lsyl word_remCongR (bi2i mSetEq)))) bian1))
		(theorem F wrLe_hiAt ((L X class) (y set) (bound q set))
			#"finiteNat y -> (pEl y (pAb q (x_digit L q = X)) <-> x_digit L y = X)"
			'(syl5bb
				(bitr bElCv
					(!! mBeta q @ aneqd bFin (Lsyl Teqeq1 @ Lsyl Taddeq2 @ Lsyl Tmuleq2 (bi2i mSetEq)))) bian1))
		(theorem F wrLe_loEq ((X R class)) #"pNat R /\ paRem X word_mod8 R -> wr_lo X = R"
			(fresh
				'(sylc (!! pTheid x) anl @ !! iald y @ exp @ bitrd (Lsyl (!! wrLe_loAt r) anr) @ bitrd
					(ibid
						(exp @ word_uniqueD (La1i word_mod8Nat) (Lsyl bNatCv anlr) (Lsyl anl anll) anr
							(Lsyl anr anll)) (exp @ mpbird (Lsyl word_remCongR anr) (Lsyl anr anll)))
					(bicomd (Lsyl bSingleAt anr)))))
		(theorem F wrLe_lo ((X class)) #"pNat X -> pNat (wr_lo X) /\ paRem X word_mod8 (wr_lo X)"
			(fresh
				'(!! opsUse r (ax_mp wrLe_pos (ax_mp word_mod8Nat word_remTotal)) @ iand
					(mpbird (Lsyl bNatCong @ Lsyl wrLe_loEq @ iand (Lsyl bNatCv anrl) anrr) (Lsyl bNatCv anrl))
					(mpbird (Lsyl word_remCongR @ Lsyl wrLe_loEq @ iand (Lsyl bNatCv anrl) anrr) anrr))))
		(theorem F wrLe_hiEq ((X Q class)) #"pNat X /\ (pNat Q /\ x_digit (wr_lo X) Q = X) -> wr_hi X = Q"
			(fresh
				'(sylc (!! pTheid x) anrl @ !! iald y @ exp @ bitrd (Lsyl (!! wrLe_hiAt q) anr) @ bitrd
					(ibid
						(exp @ wrLe_quoD (Lsyl (Lsyl anl wrLe_lo) (Lsyl anl anll)) (Lsyl bNatCv anlr)
							(Lsyl anrl anll) anr (Lsyl anrr anll))
						(exp @ mEqTrd (Lsyl Taddeq2 (Tmuleq2d anr)) (Lsyl anrr anll)))
					(bicomd (Lsyl bSingleAt anr)))))
		(theorem F wr_divmod ((X class))
			#"pNat X -> (pNat (wr_lo X) /\ paLT (wr_lo X) word_mod8) /\ (pNat (wr_hi X) /\ x_digit (wr_lo X) (wr_hi X) = X)"
			(mm1-proof
				(let*
					((qn '(Lsyl bNatCv anrl))
						(eq
							`(mEqTrd (Daddcom (Lsyl (Lsyl anl wrLe_lo) anl) (wrLe_radix ,qn))
								(mEqTrd (Lsyl Taddeq1 (Dmulcom (La1i word_mod8Nat) ,qn)) anrr)))
						(hq `(Lsyl wrLe_hiEq (iand anl (iand ,qn ,eq)))))
					(fresh
						`(iand (iand (Lsyl anl wrLe_lo) (Lsyl anl (Lsyl anr wrLe_lo)))
							(!! opsUse q (Lsyl anr (Lsyl anr wrLe_lo))
								(iand (mpbird (Lsyl bNatCong ,hq) ,qn) (mEqTrd (Lsyl Taddeq2 (Tmuleq2d ,hq)) ,eq))))))))
		(theorem F wr_divmodEq ((X R Q class))
			#"pNat R -> paLT R word_mod8 -> pNat Q -> x_digit R Q = X -> wr_lo X = R /\ wr_hi X = Q"
			(let*
				((nr '(Lsyl anl (Lsyl anl anl))) (nq '(Lsyl anr anl))
					(quo
						`(word_quoI ,nq
							(mEqTrd (Lsyl Taddeq1 (Dmulcom ,nq (La1i word_mod8Nat)))
								(mEqTrd (Daddcom (wrLe_radix ,nq) ,nr) anr))))
					(lo `(Lsyl wrLe_loEq (iand ,nr (iand (Lsyl anr (Lsyl anl anl)) ,quo)))))
				`(exp
					(exp
						(exp
							(iand ,lo
								(Lsyl wrLe_hiEq (iand (mpbid (Lsyl bNatCong anr) (sylc pAddNat ,nr (wrLe_radix ,nq))) (iand ,nq (mEqTrd (Lsyl Taddeq1 ,lo) anr))))))))))
		(theorem F wrLe_hiTop
			((G H wff) (X K L Q class) (nx #"G -> pNat X") (nl #"G -> pNat L") (nk #"G -> pNat K")
				(lt #"G -> paLT X (pMul word_mod8 K)") (le #"G -> word_le K Q") (e #"G -> x_digit L Q = X"))
			#"G -> H"
			(fresh
				'(!! opsUse k le @ word_noUp (anwl nx)
					(sylc pAddNat (anwl nl) (wrLe_radix (Lsyl bNatCv anrl))) (anwl lt) @ mEqTrd
					(Daddlass (wrLe_radix (anwl nk)) (anwl nl) (wrLe_radix (Lsyl bNatCv anrl))) @ mEqTrd
					(Lsyl Taddeq2 (opsSym (Dmuladd (La1i word_mod8Nat) (anwl nk) (Lsyl bNatCv anrl)))) @
					mEqTrd (Lsyl Taddeq2 (Tmuleq2d anrr)) (anwl e))))
		(theorem F wr_hiBound ((X K class))
			#"pNat X -> pNat K -> paLT X (pMul word_mod8 K) -> paLT (wr_hi X) K"
			'(exp @ exp @ Lmpd (sylc word_compare (Lsyl anrl (Lsyl wr_divmod anll)) anlr) @ eord
				(exp @ wrLe_hiTop (anwl anll) (anwl (Lsyl anll (Lsyl wr_divmod anll))) (anwl anlr) (anwl anr)
					anr (anwl (Lsyl anrr (Lsyl wr_divmod anll)))) idd))))
