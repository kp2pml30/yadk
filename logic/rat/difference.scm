(define-library (logic rat difference)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic rat order) F) logic/rat/order:))
	(export F)
	(begin
		(define F (unit "logic/rat/difference"))
		(import-unit F logic/rat/order:F)
		(define F (congr-lemmas F '((lt_rat 2 #true))))
		(theorem F lt_add_rat ((X D class)) #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → X <rat op add_rat X D"
			(proof
				(p #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → pNat (num X)" (Lsyl num_nat anl))
				(q #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → pNat (den X)" (Lsyl den_nat anl))
				(nq #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → ¬ den X = mz" (Lsyl den_ne anl))
				(r #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → pNat (num D)" (Lsyl num_nat anrl))
				(s #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → pNat (den D)" (Lsyl den_nat anrl))
				(ns #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → ¬ den D = mz" (Lsyl den_ne anrl))
				(x #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → X = frac (num X) (den X)" (Lsyl rat_frac anl))
				(t #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → op add_rat X D = frac (pAdd (pMul (num X) (den D)) (pMul (num D) (den X))) (pMul (den X) (den D))"
					(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand x (Lsyl rat_frac anrl)))) (frac_addd p q nq r s ns)))
				(o #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → pAdd (pMul (num X) (pMul (den X) (den D))) (pMul (pMul (num D) (den X)) (den X)) = pMul (pAdd (pMul (num X) (den D)) (pMul (num D) (den X))) (den X)" (by poly))
				(l #"X ∈ rat ∧ (D ∈ rat ∧ ¬ D = of_nat_rat mz) → paLT (pMul (num X) (pMul (den X) (den D))) (pMul (pAdd (pMul (num X) (den D)) (pMul (num D) (den X))) (den X))"
					(mpbid (Lsyl ordLtCongR o) (lt_add_nat (sylc pMulNat p (sylc pMulNat q s)) (sylc pMulNat (sylc pMulNat r q) q)
						(mul_ne (sylc pMulNat r q) (mul_ne r (Lsyl num_ne anr) q nq) q nq))))
				(mpbird (Lsyl congr_lt_rat (iand x t))
					(mpbird (lt_fracd p q nq (sylc pAddNat (sylc pMulNat p s) (sylc pMulNat r q)) (sylc pMulNat q s) (mul_ne q nq s ns)) l))))
		(theorem F frac_ne ((G wff) (K B class) (k #"G → pNat K") (n #"G → ¬ K = mz") (b #"G → pNat B") (nb #"G → ¬ B = mz")) #"G → ¬ frac K B = of_nat_rat mz"
			(proof
				(e #"G ∧ frac K B = of_nat_rat mz → pMul K (ms mz) = pMul mz B"
					(frac_same (anwl k) (anwl b) (anwl nb) (La1i pZeroNat) (La1i one_nat) (La1i one_ne) anr))
				(Lmpd n (con3d (exp (mEqTrd (opsSym (Dmul12 (anwl k))) (mEqTrd e (Dmul01 (anwl b)))))))))
		(theorem F difference_at ((X Y class) (j set))
			#"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → op add_rat X (frac (ms j) (pMul (den X) (den Y))) = Y"
			(proof
				(p #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pNat (num X)" (anwl (Lsyl num_nat anl)))
				(q #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pNat (den X)" (anwl (Lsyl den_nat anl)))
				(nq #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → ¬ den X = mz" (anwl (Lsyl den_ne anl)))
				(r #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pNat (num Y)" (anwl (Lsyl num_nat anr)))
				(s #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pNat (den Y)" (anwl (Lsyl den_nat anr)))
				(ns #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → ¬ den Y = mz" (anwl (Lsyl den_ne anr)))
				(k #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pNat (ms j)" (Lsyl pSuccNat (Lsyl indNatCv anrl)))
				(qs #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pNat (pMul (den X) (den Y))" (sylc pMulNat q s))
				(o1 #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pMul (pAdd (pMul (num X) (pMul (den X) (den Y))) (pMul (ms j) (den X))) (den Y) = pMul (pAdd (ms (pMul (num X) (den Y))) j) (pMul (den X) (den Y))" (by poly))
				(o2 #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pMul (pMul (num Y) (den X)) (pMul (den X) (den Y)) = pMul (num Y) (pMul (den X) (pMul (den X) (den Y)))" (by poly))
				(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand (anwl (Lsyl rat_frac anl)) (La1i mEqId))))
					(mEqTrd (frac_addd p q nq k qs (mul_ne q nq s ns))
						(mEqTrd (cross_frac (sylc pAddNat (sylc pMulNat p qs) (sylc pMulNat k q)) (sylc pMulNat q qs) (mul_ne q nq qs (mul_ne q nq s ns)) r s ns
								(mEqTrd o1 (mEqTrd (Lsyl Tmuleq1 anrr) o2)))
							(opsSym (anwl (Lsyl rat_frac anr))))))))
		(theorem F difference_exists ((X Y class) (bound d set)) #"X ∈ rat ∧ Y ∈ rat → X <rat Y → ∃ d (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y)"
			(proof
				(qs #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pNat (pMul (den X) (den Y))"
					(anwl (sylc pMulNat (Lsyl den_nat anl) (Lsyl den_nat anr))))
				(ne #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → ¬ pMul (den X) (den Y) = mz"
					(anwl (mul_ne (Lsyl den_nat anl) (Lsyl den_ne anl) (Lsyl den_nat anr) (Lsyl den_ne anr))))
				(nj #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → pNat j" (Lsyl indNatCv anrl))
				(kn #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → ¬ ms j = mz" (Lsyl pPeano1 nj))
				(i #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → frac (ms j) (pMul (den X) (den Y)) ∈ rat"
					(Lsyl frac_in_rat (iand (iand (Lsyl pSuccNat nj) qs) ne)))
				(h #"d = frac (ms j) (pMul (den X) (den Y)) → ((d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) ↔ (frac (ms j) (pMul (den X) (den Y)) ∈ rat ∧ ¬ frac (ms j) (pMul (den X) (den Y)) = of_nat_rat mz ∧ op add_rat X (frac (ms j) (pMul (den X) (den Y))) = Y))"
					(aneqd (aneqd mem_congr (noteqd Teqeq1)) (Lsyl Teqeq1 (Lsyl congr_op (iand (La1i mEqId) (iand (La1i mEqId) Lid))))))
				(s #"(X ∈ rat ∧ Y ∈ rat) ∧ (finiteNat j ∧ pAdd (ms (pMul (num X) (den Y))) j = pMul (num Y) (den X)) → ∃ d (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y)"
					(!! with d (Lsyl mem_is_set i) (iand (iand i (frac_ne (Lsyl pSuccNat nj) kn qs ne)) difference_at) h))
				(exp (!! opsUse j anr (Lsyl s (iand anll anr))))))
		(theorem F pub lt_rat_difference ((X Y class) (bound d set)) #"X ∈ rat ∧ Y ∈ rat → (X <rat Y ↔ ∃ d (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y))"
			'(ibid (!! difference_exists d) (Lcom12 (!! eex d (expcom
				(mpbid (Lsyl congr_lt_rat (iand (La1i mEqId) anrr)) (Lsyl lt_add_rat (iand anll anrl))))))))
		(theorem F pub add_lt_rat ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → X <rat Y → op add_rat X Z <rat op add_rat Y Z"
			(proof
				(m #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) → monoid rat add_rat (of_nat_rat mz)" (La1i monoid_add_rat))
				(c #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) → commutative rat add_rat" (La1i commutative_add_rat))
				(e #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) → op add_rat (op add_rat X Z) d = op add_rat (op add_rat X d) Z" (by algebra))
				(s #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ (d ∈ rat ∧ ¬ d = of_nat_rat mz ∧ op add_rat X d = Y) → op add_rat X Z <rat op add_rat Y Z"
					(mpbid (Lsyl congr_lt_rat (iand (La1i mEqId) (mEqTrd e (Lsyl congr_op (iand (La1i mEqId) (iand anrr (La1i mEqId)))))))
						(Lsyl lt_add_rat (iand (anwl (Lsyl add_closed_rat (iand anll anr))) anrl))))
				(syld (Lsyl (bi1d (!! lt_rat_difference d)) anl) (Lcom12 (!! eex d (expcom s))))))
		(theorem F pub add_cancel_rat ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → op add_rat X Z = op add_rat Y Z → X = Y"
			(proof
				(i #"(X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ op add_rat X Z = op add_rat Y Z → ¬ op add_rat Y Z <rat op add_rat Y Z" (anwl (Lsyl lt_rat_irrefl (Lsyl add_closed_rat (iand anlr anr)))))
				(a #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ op add_rat X Z = op add_rat Y Z) ∧ X <rat Y → X = Y"
					(sylc absurd (anwl i) (mpbid (Lsyl congr_lt_rat (iand anlr (La1i mEqId))) (Lmpd anr (anwll add_lt_rat)))))
				(b #"((X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat) ∧ op add_rat X Z = op add_rat Y Z) ∧ Y <rat X → X = Y"
					(sylc absurd (anwl i) (mpbid (Lsyl congr_lt_rat (iand (La1i mEqId) anlr)) (Lmpd anr (anwll (Lsyl add_lt_rat (iand (iand anlr anll) anr)))))))
				(exp (Lmpd (anwl (Lsyl lt_rat_total anl)) (eord (eord (exp a) idd) (exp b))))))
		(define two '(anl (La1i one_nat) (La1i one_ne) anr (La1i one_nat) (La1i one_ne)))
		(theorem F pub of_nat_rat_add ((M N class)) #"pNat M ∧ pNat N → op add_rat (of_nat_rat M) (of_nat_rat N) = of_nat_rat (pAdd M N)"
			`(mEqTrd (frac_addd ,@two) (Lsyl frac_eqs (iand (sylc pAddEq (Dmul12 anl) (Dmul12 anr)) (La1i (ax_mp one_nat (Dmul12 Lid)))))))
		(theorem F pub of_nat_rat_mul ((M N class)) #"pNat M ∧ pNat N → op mul_rat (of_nat_rat M) (of_nat_rat N) = of_nat_rat (pMul M N)"
			`(mEqTrd (frac_muld ,@two) (Lsyl frac_eqs (iand (La1i mEqId) (La1i (ax_mp one_nat (Dmul12 Lid)))))))
		(theorem F pub of_nat_rat_eq ((M N class)) #"pNat M ∧ pNat N → (of_nat_rat M = of_nat_rat N ↔ M = N)"
			'(bitrd (Lsyl (imp frac_eq) (iand (iand (iand anl (La1i one_nat)) (La1i one_ne)) (iand (iand anr (La1i one_nat)) (La1i one_ne)))) (Teqeqd (Dmul12 anl) (Dmul12 anr))))
		(theorem F pub of_nat_rat_lt ((M N class)) #"pNat M ∧ pNat N → (of_nat_rat M <rat of_nat_rat N ↔ paLT M N)"
			`(bitrd (lt_fracd ,@two) (lt_eq (Dmul12 anl) (Dmul12 anr))))
))
