(define-library (logic rat order)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic rat algebra) F) logic/rat/algebra:))
	(export F)
	(begin
		(define F (unit "logic/rat/order"))
		(import-unit F logic/rat/algebra:F)
		(def F lt_rat ((X Y class)) wff #"paLT (pMul (num X) (den Y)) (pMul (num Y) (den X))")
		(infixl F lt_rat #"<rat" 50)
		(theorem F lt_fracd ((G wff) (A B C D class) (a #"G → pNat A") (b #"G → pNat B") (nb #"G → ¬ B = mz") (c #"G → pNat C") (d #"G → pNat D") (nd #"G → ¬ D = mz"))
			#"G → (frac A B <rat frac C D ↔ paLT (pMul A D) (pMul C B))"
			(proof
				(x #"G → frac A B ∈ rat" (Lsyl frac_in_rat (iand (iand a b) nb)))
				(y #"G → frac C D ∈ rat" (Lsyl frac_in_rat (iand (iand c d) nd)))
				(p #"G → pNat (num (frac A B))" (Lsyl num_nat x))
				(q #"G → pNat (den (frac A B))" (Lsyl den_nat x))
				(r #"G → pNat (num (frac C D))" (Lsyl num_nat y))
				(s #"G → pNat (den (frac C D))" (Lsyl den_nat y))
				(e #"G → pMul A (den (frac A B)) = pMul (num (frac A B)) B" (frac_same a b nb p q (Lsyl den_ne x) (Lsyl rat_frac x)))
				(f #"G → pMul C (den (frac C D)) = pMul (num (frac C D)) D" (frac_same c d nd r s (Lsyl den_ne y) (Lsyl rat_frac y)))
				(l1 #"G → pMul (pMul (num (frac A B)) (den (frac C D))) (pMul B D) = pMul (pMul (num (frac A B)) B) (pMul (den (frac C D)) D)" (by poly))
				(l2 #"G → pMul (pMul A (den (frac A B))) (pMul (den (frac C D)) D) = pMul (pMul A D) (pMul (den (frac A B)) (den (frac C D)))" (by poly))
				(r1 #"G → pMul (pMul (num (frac C D)) (den (frac A B))) (pMul B D) = pMul (pMul (num (frac C D)) D) (pMul (den (frac A B)) B)" (by poly))
				(r2 #"G → pMul (pMul C (den (frac C D))) (pMul (den (frac A B)) B) = pMul (pMul C B) (pMul (den (frac A B)) (den (frac C D)))" (by poly))
				(bitrd (lt_mul_iff (sylc pMulNat p s) (sylc pMulNat r q) (sylc pMulNat b d) (mul_ne b nb d nd))
					(bitr4d (lt_eq (mEqTrd l1 (mEqTrd (Lsyl Tmuleq1 (opsSym e)) l2)) (mEqTrd r1 (mEqTrd (Lsyl Tmuleq1 (opsSym f)) r2)))
						(lt_mul_iff (sylc pMulNat a d) (sylc pMulNat c b) (sylc pMulNat q s) (mul_ne q (Lsyl den_ne x) s (Lsyl den_ne y)))))))
		(theorem F pub lt_frac ((A B C D class))
			#"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ (pNat C ∧ pNat D ∧ ¬ D = mz) → (frac A B <rat frac C D ↔ paLT (pMul A D) (pMul C B))"
			'(lt_fracd (Lsyl anll anl) (Lsyl anlr anl) (Lsyl anr anl) (Lsyl anll anr) (Lsyl anlr anr) (Lsyl anr anr)))
		(theorem F pub lt_rat_irrefl ((X class)) #"X ∈ rat → ¬ X <rat X" '(Lsyl ordIrrefl (sylc pMulNat num_nat den_nat)))
		(theorem F pub lt_rat_trans ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → X <rat Y ∧ Y <rat Z → X <rat Z"
			(proof
				(p #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → pNat (num X)" (anwl (Lsyl num_nat anll)))
				(q #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → pNat (den X)" (anwl (Lsyl den_nat anll)))
				(r #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → pNat (num Y)" (anwl (Lsyl num_nat anlr)))
				(s #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → pNat (den Y)" (anwl (Lsyl den_nat anlr)))
				(u #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → pNat (num Z)" (anwl (Lsyl num_nat anr)))
				(v #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → pNat (den Z)" (anwl (Lsyl den_nat anr)))
				(m1 #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → pMul (pMul (num X) (den Y)) (den Z) = pMul (pMul (num X) (den Z)) (den Y)" (by poly))
				(m2 #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → pMul (pMul (num Y) (den X)) (den Z) = pMul (pMul (num Y) (den Z)) (den X)" (by poly))
				(m3 #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → pMul (pMul (num Z) (den Y)) (den X) = pMul (pMul (num Z) (den X)) (den Y)" (by poly))
				(a #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → paLT (pMul (pMul (num X) (den Z)) (den Y)) (pMul (pMul (num Y) (den Z)) (den X))"
					(mpbid (lt_eq m1 m2) (lt_mul (sylc pMulNat p s) v (anwl (Lsyl den_ne anr)) anrl)))
				(b #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (X <rat Y ∧ Y <rat Z) → paLT (pMul (pMul (num Y) (den Z)) (den X)) (pMul (pMul (num Z) (den X)) (den Y))"
					(mpbid (lt_eq (La1i mEqId) m3) (lt_mul (sylc pMulNat r v) q (anwl (Lsyl den_ne anll)) anrr)))
				(exp (lt_cancel (sylc pMulNat p v) (sylc pMulNat u q) s (Lmpd b (sylc ordTrans (sylc pMulNat (sylc pMulNat p v) s) a))))))
		(theorem F eq_of_cross ((X Y class)) #"(X ∈ rat ∧ Y ∈ rat) ∧ pMul (num X) (den Y) = pMul (num Y) (den X) → X = Y"
			'(mEqTrd (anwl (Lsyl rat_frac anl)) (mEqTrd
				(cross_frac (anwl (Lsyl num_nat anl)) (anwl (Lsyl den_nat anl)) (anwl (Lsyl den_ne anl)) (anwl (Lsyl num_nat anr)) (anwl (Lsyl den_nat anr)) (anwl (Lsyl den_ne anr)) anr)
				(opsSym (anwl (Lsyl rat_frac anr))))))
		(theorem F pub lt_rat_total ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → X <rat Y ∨ X = Y ∨ Y <rat X"
			(proof
				(a #"X ∈ rat ∧ Y ∈ rat → pNat (pMul (num X) (den Y))" (sylc pMulNat (Lsyl num_nat anl) (Lsyl den_nat anr)))
				(b #"X ∈ rat ∧ Y ∈ rat → pNat (pMul (num Y) (den X))" (sylc pMulNat (Lsyl num_nat anr) (Lsyl den_nat anl)))
				(e #"((X ∈ rat ∧ Y ∈ rat) ∧ ¬ X <rat Y) ∧ ¬ Y <rat X → X = Y" (Lsyl eq_of_cross (iand anll (eq_of_not_lt (anwll a) (anwll b) anlr anr))))
				(casesd (exp (orld (orld anr))) (exp (casesd (exp (orrd anr)) (exp (orld (orrd e))))))))
		# The inverse, and the half
		(theorem F num_ne ((X class)) #"X ∈ rat ∧ ¬ X = of_nat_rat mz → ¬ num X = mz"
			(proof
				(n #"X ∈ rat ∧ num X = mz → pNat (num X)" (anwl num_nat))
				(d #"X ∈ rat ∧ num X = mz → pNat (den X)" (anwl den_nat))
				(o #"X ∈ rat ∧ num X = mz → pMul (num X) (ms mz) = pMul mz (den X)" (mEqTrd (Lsyl Tmuleq1 anr) (mEqTrd (Dmul01 (La1i one_nat)) (opsSym (Dmul01 d)))))
				(z #"X ∈ rat ∧ num X = mz → X = of_nat_rat mz"
					(mEqTrd (anwl rat_frac) (cross_frac n d (anwl den_ne) (La1i pZeroNat) (La1i one_nat) (La1i one_ne) o)))
				(Lmpd anr (con3d (exp (Lsyl z (iand anll anr)))))))
		(theorem F pub inverse_in_rat ((X class)) #"X ∈ rat ∧ ¬ X = of_nat_rat mz → frac (den X) (num X) ∈ rat"
			'(Lsyl frac_in_rat (iand (iand (anwl den_nat) (anwl num_nat)) num_ne)))
		(theorem F pub mul_inverse_rat ((X class)) #"X ∈ rat ∧ ¬ X = of_nat_rat mz → op mul_rat X (frac (den X) (num X)) = of_nat_rat (ms mz)"
			(proof
				(n #"X ∈ rat ∧ ¬ X = of_nat_rat mz → pNat (num X)" (anwl num_nat))
				(d #"X ∈ rat ∧ ¬ X = of_nat_rat mz → pNat (den X)" (anwl den_nat))
				(o #"X ∈ rat ∧ ¬ X = of_nat_rat mz → pMul (pMul (num X) (den X)) (ms mz) = pMul (ms mz) (pMul (den X) (num X))" (by poly))
				(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand (anwl rat_frac) (La1i mEqId))))
					(mEqTrd (frac_muld n d (anwl den_ne) d n num_ne)
						(cross_frac (sylc pMulNat n d) (sylc pMulNat d n) (mul_ne d (anwl den_ne) n num_ne) (La1i one_nat) (La1i one_nat) (La1i one_ne) o)))))
		(theorem F two_nat () #"pNat (ms (ms mz))" '(ax_mp one_nat pSuccNat))
		(theorem F two_ne () #"¬ ms (ms mz) = mz" '(ax_mp one_nat pPeano1))
		(theorem F pub add_halves_rat ((X class))
			#"X ∈ rat → op add_rat (op mul_rat X (frac (ms mz) (ms (ms mz)))) (op mul_rat X (frac (ms mz) (ms (ms mz)))) = X"
			(proof
				(n #"X ∈ rat → pNat (num X)" num_nat)
				(d #"X ∈ rat → pNat (den X)" den_nat)
				(h #"X ∈ rat → op mul_rat X (frac (ms mz) (ms (ms mz))) = frac (pMul (num X) (ms mz)) (pMul (den X) (ms (ms mz)))"
					(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand rat_frac (La1i mEqId)))) (frac_muld n d den_ne (La1i one_nat) (La1i two_nat) (La1i two_ne))))
				(a #"X ∈ rat → pNat (pMul (num X) (ms mz))" (sylc pMulNat n (La1i one_nat)))
				(b #"X ∈ rat → pNat (pMul (den X) (ms (ms mz)))" (sylc pMulNat d (La1i two_nat)))
				(nb #"X ∈ rat → ¬ pMul (den X) (ms (ms mz)) = mz" (mul_ne d den_ne (La1i two_nat) (La1i two_ne)))
				(o #"X ∈ rat → pMul (pAdd (pMul (pMul (num X) (ms mz)) (pMul (den X) (ms (ms mz)))) (pMul (pMul (num X) (ms mz)) (pMul (den X) (ms (ms mz))))) (den X) = pMul (num X) (pMul (pMul (den X) (ms (ms mz))) (pMul (den X) (ms (ms mz))))" (by poly))
				(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand h h))) (mEqTrd (frac_addd a b nb a b nb)
					(mEqTrd (cross_frac (sylc pAddNat (sylc pMulNat a b) (sylc pMulNat a b)) (sylc pMulNat b b) (mul_ne b nb b nb) n d den_ne o) (opsSym rat_frac))))))
))
