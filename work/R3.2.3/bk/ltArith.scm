# Transpiled once from R3.2.3/bk/ltArith.mm1 at e2fee3e7400c; this is the source
(define-library (R3.2.3 bk ltArith)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 a64 sem) F) R3.2.3/a64/sem:))
	(export F)
	(begin
		(define F (unit "R3.2.3/bk/ltArith"))
		(import-unit F R3.2.3/a64/sem:F)
		# Common addends, half-open ranges, and the quotient of a word by its half modulus.
		(theorem F bkU_leNot ((G wff) (A B class) (nb #"G -> pNat B") (le #"G -> word_le A B"))
			#"G -> ~ paLT B A"
			(fresh
				'(inotda @ !! opsUse k (anwl le) @ word_noUp (anwll nb) (Lsyl indNatCv anrl) (anwl anr) anrr)))
		(theorem F bkU_ltOf
			((G wff) (A B class) (na #"G -> pNat A") (nb #"G -> pNat B") (no #"G -> ~ word_le B A"))
			#"G -> paLT A B"
			'(Lmpd (sylc word_compare na nb) @ eord (Lsyl absurd no) (La1i Lid)))
		(theorem F bkU_leftLe ((G wff) (A B X class) (nb #"G -> pNat B") (eq #"G -> pAdd A B = X"))
			#"G -> word_le A X"
			'(word_leI nb eq))
		(theorem F bkU_rightLe
			((G wff) (A B X class) (na #"G -> pNat A") (nb #"G -> pNat B") (eq #"G -> pAdd A B = X"))
			#"G -> word_le B X"
			'(word_leI na (mEqTrd (Daddcom nb na) eq)))
		(theorem F bkU_addLE
			((G wff) (X A B class) (nx #"G -> pNat X") (na #"G -> pNat A") (le #"G -> word_le A B"))
			#"G -> word_le (pAdd X A) (pAdd X B)"
			(fresh
				'(!! opsUse k le @ word_leI (Lsyl indNatCv anrl) @ mEqTrd
					(Daddass (anwl nx) (anwl na) (Lsyl indNatCv anrl)) (Lsyl Taddeq2 anrr))))
		(theorem F bkU_leLT
			((G wff) (A B C class) (na #"G -> pNat A") (le #"G -> word_le A B") (lt #"G -> paLT B C"))
			#"G -> paLT A C"
			(fresh
				'(!! opsUse k le @ !! opsUse j (anwl lt) @ word_ltI
					(sylc pAddNat (Lsyl indNatCv (anwl anrl)) (Lsyl indNatCv anrl)) @ mEqTrd
					(opsSym
						(Daddass (Lsyl pSuccNat (anwll na)) (Lsyl indNatCv (anwl anrl)) (Lsyl indNatCv anrl)))
					@ mEqTrd
					(Lsyl Taddeq1
						(mEqTrd (DaddS1 (anwll na) (Lsyl indNatCv (anwl anrl))) (Lsyl Tsuceq (anwl anrr))))
					anrr)))
		(theorem F bkU_noUp
			((G wff) (A B C class) (na #"G -> pNat A") (le #"G -> word_le B A") (lt #"G -> paLT A C"))
			#"G -> ~ C = B"
			'(inotda @ sylc absurd (anwl (bkU_leNot na le)) (mpbid (Lsyl ordLtCongR anr) (anwl lt))))
		(theorem F bkU_ltRight
			((G wff) (A B K class) (na #"G -> pNat A") (nk #"G -> pNat K") (nb #"G -> pNat B")
				(lt #"G -> paLT A B"))
			#"G -> paLT (pAdd A K) (pAdd B K)"
			'(mpbird (bitrd (Lsyl word_ltCongL (Daddcom na nk)) (Lsyl ordLtCongR (Daddcom nb nk)))
				(bkM_addLtD nk na lt)))
		(theorem F bkU_sumLt
			((G wff) (A B C D class) (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(ac #"G -> paLT A C") (bd #"G -> paLT B D"))
			#"G -> paLT (pAdd A B) (pAdd C D)"
			'(Lmpd (bkM_addLtD nc nb bd) (sylc ordTrans (sylc pAddNat na nb) (bkU_ltRight na nb nc ac))))
		(theorem F bkU_cancelL
			((G wff) (K A B class) (nk #"G -> pNat K") (na #"G -> pNat A") (nb #"G -> pNat B")
				(lt #"G -> paLT (pAdd K A) (pAdd K B)"))
			#"G -> paLT A B"
			'(bkU_ltOf na nb
				(inotda @ sylc absurd
					(bkU_leNot (sylc pAddNat (anwl nk) (anwl na)) (bkU_addLE (anwl nk) (anwl nb) anr))
					(anwl lt))))
		(theorem F bkU_quot
			((G wff) (H X Q T A B class) (nh #"G -> pNat H") (nq #"G -> pNat Q") (nt #"G -> pNat T")
				(na #"G -> pNat A") (nb #"G -> pNat B") (pos #"G -> paLT mz H") (lt #"G -> paLT T H")
				(lb #"G -> paLT B H") (eq #"G -> X = pAdd (pMul Q H) T") (ab #"G -> X = pAdd (pMul A H) B"))
			#"G -> Q = A"
			'(Lsyl anl
				(bkM_digit nh nq na nt nb pos lt lb
					(mEqTrd (Lsyl Taddeq1 (Dmulcom nh nq)) @ mEqTrd (opsSym eq) @ mEqTrd ab
						(Lsyl Taddeq1 (Dmulcom na nh))))))
		(def F bk_topBit ((H X Q class)) wff #"(Q = mz /\ paLT X H) \/ (Q = u1 /\ ~ paLT X H)")
		(theorem F pub bk_topQuot
			((G wff) (H X Q T class) (nh #"G -> pNat H") (pos #"G -> paLT mz H") (nx #"G -> pNat X")
				(wx #"G -> paLT X (pAdd H H)") (nq #"G -> pNat Q") (nt #"G -> pNat T") (lt #"G -> paLT T H")
				(eq #"G -> X = pAdd (pMul Q H) T"))
			#"G -> bk_topBit H X Q"
			(mm1-proof
				(let* ((nk '(Lsyl indNatCv anrl)) (e 'anrr))
					(fresh
						`(Lmpd (sylc word_compare nx nh)
							(eord
								(exp (!! opsUse k anr (orrd (iand (bkU_quot (anwll nh) (anwll nq) (anwll nt) (La1i tu1) ,nk (anwll pos) (anwll lt) (bkU_cancelL (anwll nh) ,nk (anwll nh) (mpbird (Lsyl word_ltCongL ,e) (anwll wx))) (anwll eq) (mEqTrd (opsSym ,e) (Lsyl Taddeq1 (opsSym (mEqTrd (Lsyl Tmuleq1 (La1i Tb10)) (Dmul11 (anwll nh))))))) (anwl (bkU_leNot (anwl nx) anr))))))
								(exp (orld (iand (bkU_quot (anwl nh) (anwl nq) (anwl nt) (La1i pZeroNat) (anwl nx) (anwl pos) (anwl lt) anr (anwl eq) (opsSym (mEqTrd (Lsyl Taddeq1 (Dmul01 (anwl nh))) (Dadd01 (anwl nx))))) anr)))))))))))
