# Transpiled once from R3.2.1/stage/R2.1.1/cpu/immword.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 cpu immword)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R2.1.1 cpu decode) F) R3.2.1/stage/R2.1.1/cpu/decode:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/cpu/immword"))
		(import-unit F R3.2.1/stage/R2.1.1/cpu/decode:F)
		# If sb + r = 256 and sh + s = k, the gap after appending b is r + 256*s
		(def F local x_bound ((A K class)) wff #"pNat A /\ paLT A K")
		(theorem F x_radixNat ((T wff) (A class) (a #"T -> pNat A")) #"T -> pNat (pMul word_mod8 A)"
			'(sylc pMulNat (La1i word_mod8Nat) a))
		(theorem F x_digitGap
			((T wff) (B H R S K class) (b #"T -> pNat B") (h #"T -> pNat H") (r #"T -> pNat R")
				(s #"T -> pNat S") (gapB #"T -> pAdd (ms B) R = word_mod8") (gapH #"T -> pAdd (ms H) S = K"))
			#"T -> paLT (x_digit B H) (pMul word_mod8 K)"
			'(word_ltI (sylc pAddNat r (x_radixNat s)) @ mEqTrd
				(Lsyl Taddeq1 (opsSym (DaddS1 b (x_radixNat h)))) @ mEqTrd
				(Dadd4 (Lsyl pSuccNat b) (x_radixNat h) r (x_radixNat s)) @ mEqTrd
				(Taddeqd gapB (opsSym (Dmuladd (La1i word_mod8Nat) h s))) @ mEqTrd
				(Daddcom (La1i word_mod8Nat) (x_radixNat (sylc pAddNat h s))) @ mEqTrd
				(opsSym (DmulS2 (La1i word_mod8Nat) (sylc pAddNat h s))) @ Lsyl Tmuleq2
				(mEqTrd (opsSym (DaddS1 h s)) gapH)))
		(theorem F x_digitBound
			((T wff) (B H K class) (b #"T -> x_bound B word_mod8") (h #"T -> x_bound H K"))
			#"T -> x_bound (x_digit B H) (pMul word_mod8 K)"
			(fresh
				'(iand (sylc pAddNat (Lsyl anl b) (x_radixNat (Lsyl anl h))) @ !! opsUse r (Lsyl anr b) @ !!
					opsUse s (anwl (Lsyl anr h)) @ x_digitGap (anwll (Lsyl anl b)) (anwll (Lsyl anl h))
					(anwl (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl) (anwl anrr) anrr)))
		(theorem F x_scaleOne ((A class)) #"pNat A -> pMul u1 A = A"
			'(mEqTrd (La1i (Tmuleq1 Tb10)) (Dmul11 Lid)))
		(theorem F x_twice ((A B C class) (b #"pNat B") (e #"pNat A -> pMul B A = C"))
			#"pNat A -> pMul (Tb0 B) A = Tb0 C"
			'(mEqTrd (Daddmul (La1i b) (La1i b) Lid) (Lsyl Tb0eq e)))
		(def F local x_shiftByte ((A class)) class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 A)))))))")
		(theorem F x_scaleByte ((A class)) #"pNat A -> pMul word_mod8 A = x_shiftByte A"
			'(x_twice tu80 @ x_twice tu40 @ x_twice tu20 @ x_twice tu10 @ x_twice tu8 @ x_twice tu4 @ x_twice
				tu2 @ x_twice tu1 x_scaleOne))
		(theorem F x_prepend
			((T wff) (B H K class) (nk #"pNat K") (b #"T -> x_bound B word_mod8") (h #"T -> x_bound H K"))
			#"T -> x_bound (x_digit B H) (x_shiftByte K)"
			'(iand (Lsyl anl (x_digitBound b h))
				(mpbid (La1i (ordLtCongR (x_scaleByte nk))) (Lsyl anr (x_digitBound b h)))))
		(theorem F x_fetchBound ((M P K class)) #"x_fetchAt M P K -> x_bound (x_codeAt M P K) word_mod8"
			'(iand anlr anr))
		(theorem F pub x_movImmWord ((M P I class))
			#"x_movPrefix M P I -> (pNat (x_imm M P) /\ paLT (x_imm M P) word_mod64)"
			'(Lsyl
				(x_prepend tu100000000000000 (Lsyl x_fetchBound (Lsyl anll (Lsyl anl anl))) @ x_prepend
					tu1000000000000 (Lsyl x_fetchBound (Lsyl anlr (Lsyl anl anl))) @ x_prepend tu10000000000
					(Lsyl x_fetchBound (Lsyl anr (Lsyl anl anl))) @ x_prepend tu100000000
					(Lsyl x_fetchBound (Lsyl anr anl)) @ x_prepend tu1000000
					(Lsyl x_fetchBound (Lsyl anll (Lsyl anl anr))) @ x_prepend tu10000
					(Lsyl x_fetchBound (Lsyl anlr (Lsyl anl anr))) @ x_prepend tu100
					(Lsyl x_fetchBound (Lsyl anr (Lsyl anl anr))) (Lsyl x_fetchBound (Lsyl anr anr)))
				(Lsyl anr anll)))))
