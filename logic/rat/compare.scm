(define-library (logic rat compare)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic rat difference) F) logic/rat/difference:))
	(export F)
	(begin
		(define F (unit "logic/rat/compare"))
		(import-unit F logic/rat/difference:F)
		(def F le_rat ((X Y class)) wff #"X <rat Y ∨ X = Y")
		(infixl F le_rat #"≤rat" 50)
		(theorem F lt_not_gt ((X Y class)) #"(X ∈ rat ∧ Y ∈ rat) ∧ Y <rat X → ¬ X <rat Y"
			'(Lmpd (anwl (Lsyl lt_rat_irrefl anl)) (con3d (exp (sylc lt_rat_trans (iand anll (anwl (Lsyl anl anl))) (iand anr anlr))))))
		(theorem F pub not_lt_rat ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → (¬ X <rat Y ↔ Y ≤rat X)"
			(proof
				(a #"(X ∈ rat ∧ Y ∈ rat) ∧ ¬ X <rat Y → Y ≤rat X"
					(Lmpd (anwl lt_rat_total) (eord (eord (exp (sylc absurd anlr anr)) (exp (orrd (opsSym anr)))) (exp (orld anr)))))
				(b #"(X ∈ rat ∧ Y ∈ rat) ∧ Y = X → ¬ X <rat Y"
					(mpbid (noteqd (Lsyl congr_lt_rat (iand (La1i mEqId) (opsSym anr)))) (anwl (Lsyl lt_rat_irrefl anl))))
				(ibid (exp a) (eord (exp lt_not_gt) (exp b)))))
		(theorem F pub le_rat_refl ((X class)) #"X ≤rat X" '(orr mEqId))
		(theorem F pub le_rat_trans ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → X ≤rat Y ∧ Y ≤rat Z → X ≤rat Z"
			(proof
				(a #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ X <rat Y) ∧ Y <rat Z → X ≤rat Z" (orld (sylc lt_rat_trans anll (iand anlr anr))))
				(b #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ X <rat Y) ∧ Y = Z → X ≤rat Z" (orld (mpbid (Lsyl congr_lt_rat (iand (La1i mEqId) anr)) anlr)))
				(c #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ X = Y) ∧ Y <rat Z → X ≤rat Z" (orld (mpbird (Lsyl congr_lt_rat (iand anlr (La1i mEqId))) anr)))
				(d #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ X = Y) ∧ Y = Z → X ≤rat Z" (orrd (mEqTrd anlr anr)))
				(impd (eord (exp (eord (exp a) (exp b))) (exp (eord (exp c) (exp d)))))))
		(theorem F pub le_rat_antisym ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → X ≤rat Y ∧ Y ≤rat X → X = Y"
			(proof
				(a #"((X ∈ rat ∧ Y ∈ rat) ∧ X <rat Y) ∧ Y ≤rat X → X = Y" (sylc absurd (mpbird (anwll not_lt_rat) anr) anlr))
				(impd (eord (exp (exp a)) (exp (a1d anr))))))
		(theorem F pub zero_lt_rat ((X class)) #"X ∈ rat → (of_nat_rat mz <rat X ↔ ¬ X = of_nat_rat mz)"
			(proof
				(n #"X ∈ rat ∧ X = of_nat_rat mz → ¬ of_nat_rat mz <rat X"
					(mpbird (noteqd (Lsyl congr_lt_rat (iand (La1i mEqId) anr))) (La1i (ax_mp zero_in_rat lt_rat_irrefl))))
				(z #"X ∈ rat → op add_rat (of_nat_rat mz) X = X" (Lsyl (ax_mp monoid_add_rat monoid_left) Lid))
				(p #"X ∈ rat ∧ ¬ X = of_nat_rat mz → of_nat_rat mz <rat X"
					(mpbid (Lsyl congr_lt_rat (iand (La1i mEqId) (anwl z))) (Lsyl lt_add_rat (iand (La1i zero_in_rat) Lid))))
				(ibid (con2d (exp n)) (exp p))))
		(theorem F pub zero_le_rat ((X class)) #"X ∈ rat → of_nat_rat mz ≤rat X"
			'(casesd (exp (orrd (opsSym anr))) (exp (orld (mpbird (anwl zero_lt_rat) anr)))))
		(theorem F sum_eq1 ((X Y Z class)) #"X = Y → op add_rat X Z = op add_rat Y Z" '(Lsyl congr_op (iand (La1i mEqId) (iand Lid (La1i mEqId)))))
		(theorem F product_eq1 ((X Y Z class)) #"X = Y → op mul_rat X Z = op mul_rat Y Z" '(Lsyl congr_op (iand (La1i mEqId) (iand Lid (La1i mEqId)))))
		(theorem F pub add_le_rat ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → X ≤rat Y → op add_rat X Z ≤rat op add_rat Y Z"
			'(orimd add_lt_rat (La1i sum_eq1)))
		(theorem F pub mul_ne_rat ((X Y class)) #"(X ∈ rat ∧ ¬ X = of_nat_rat mz) ∧ (Y ∈ rat ∧ ¬ Y = of_nat_rat mz) → ¬ op mul_rat X Y = of_nat_rat mz"
			(proof
				(a #"(X ∈ rat ∧ ¬ X = of_nat_rat mz) ∧ (Y ∈ rat ∧ ¬ Y = of_nat_rat mz) → X ∈ rat" anll)
				(b #"(X ∈ rat ∧ ¬ X = of_nat_rat mz) ∧ (Y ∈ rat ∧ ¬ Y = of_nat_rat mz) → Y ∈ rat" anrl)
				(n #"(X ∈ rat ∧ ¬ X = of_nat_rat mz) ∧ (Y ∈ rat ∧ ¬ Y = of_nat_rat mz) → ¬ frac (pMul (num X) (num Y)) (pMul (den X) (den Y)) = of_nat_rat mz"
					(frac_ne (sylc pMulNat (Lsyl num_nat a) (Lsyl num_nat b)) (mul_ne (Lsyl num_nat a) (Lsyl num_ne anl) (Lsyl num_nat b) (Lsyl num_ne anr))
						(sylc pMulNat (Lsyl den_nat a) (Lsyl den_nat b)) (mul_ne (Lsyl den_nat a) (Lsyl den_ne a) (Lsyl den_nat b) (Lsyl den_ne b))))
				(mpbird (noteqd (Lsyl Teqeq1 (Lsyl op_mul_rat (iand a b)))) n)))
		(theorem F mul_lt_at ((X Y Z class) (d set))
			#"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ ¬ Z = of_nat_rat mz) ∧ (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) → op mul_rat X Z <rat op mul_rat Y Z"
			(proof
				(x #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ ¬ Z = of_nat_rat mz) ∧ (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) → X ∈ rat" (anwll anll))
				(z #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ ¬ Z = of_nat_rat mz) ∧ (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) → Z ∈ rat" (anwll anr))
				(e #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ ¬ Z = of_nat_rat mz) ∧ (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) → d ∈ rat ∧ ¬ d = of_nat_rat mz" anrl)
				(s #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ ¬ Z = of_nat_rat mz) ∧ (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) → op add_rat (op mul_rat X Z) (op mul_rat d Z) = op mul_rat Y Z"
					(mEqTrd (opsSym (Lsyl add_mul_rat (iand (iand x (Lsyl anl e)) z))) (Lsyl product_eq1 anrr)))
				(mpbid (Lsyl congr_lt_rat (iand (La1i mEqId) s))
					(Lsyl lt_add_rat (iand (Lsyl mul_closed_rat (iand x z)) (iand (Lsyl mul_closed_rat (iand (Lsyl anl e) z)) (Lsyl mul_ne_rat (iand e (iand z anlr)))))))))
		(theorem F pub mul_lt_rat ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → ¬ Z = of_nat_rat mz → X <rat Y → op mul_rat X Z <rat op mul_rat Y Z"
			'(exp (syld (anwl (Lsyl (bi1d (!! lt_rat_difference d)) anl)) (Lcom12 (!! eex d (expcom mul_lt_at))))))
		(theorem F times_zero ((X Z class)) #"X ∈ rat ∧ Z = of_nat_rat mz → op mul_rat X Z = of_nat_rat mz"
			'(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand (La1i mEqId) anr))) (anwl mul_zero_rat)))
		(theorem F pub mul_le_rat ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → X ≤rat Y → op mul_rat X Z ≤rat op mul_rat Y Z"
			(proof
				(o #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ Z = of_nat_rat mz → op mul_rat X Z ≤rat op mul_rat Y Z"
					(orrd (mEqTrd (Lsyl times_zero (iand (anwl anll) anr)) (opsSym (Lsyl times_zero (iand (anwl anlr) anr))))))
				(casesd (exp (a1d o)) (exp (orimd (imp mul_lt_rat) (La1i product_eq1))))))
))
