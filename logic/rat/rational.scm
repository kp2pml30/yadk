(define-library (logic rat rational)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic rat fraction) F) logic/rat/fraction:))
	(export F)
	(begin
		(define F (unit "logic/rat/rational"))
		(import-unit F logic/rat/fraction:F)
		(def F rat ((dummy a b x set)) class #"{x | ∃ a ∃ b (pNat a ∧ pNat b ∧ ¬ b = mz ∧ x = frac a b)}")
		(def F num ((R class) (dummy a b z set)) class #"{z | ∃ a ∃ b (R = pair a b ∧ z ∈_class a)}")
		(def F den ((R class) (dummy a b z set)) class #"{z | ∃ a ∃ b (R = pair a b ∧ z ∈_class b)}")
		(theorem F num_pair ((A B class)) #"is_set A ∧ is_set B → num (pair A B) = A"
			(proof
				(in #"(is_set A ∧ is_set B) ∧ (pair A B = pair a b ∧ u ∈_class a) → u ∈_class A"
					(mpbird (Lsyl bCEval (Lsyl anl (pair_injd anll anlr (La1i set_is_set) (La1i set_is_set) anrl))) anrr))
				(ha #"a = A → (∃ b (pair A B = pair a b ∧ u ∈_class a) ↔ ∃ b (pair A B = pair A b ∧ u ∈_class A))" (by congr))
				(hb #"b = B → ((pair A B = pair A b ∧ u ∈_class A) ↔ (pair A B = pair A B ∧ u ∈_class A))" (by congr))
				(!! iald u (bitrd (La1i (!! mBeta z (!! exeqd a (!! exeqd b (aneq2d mem_at)))))
					(ibid (Lcom12 (!! eex a (!! eex b (expcom in))))
						(exp (!! with a anll (!! with b anlr (iand (La1i mEqId) anr) hb) ha)))))))
		(theorem F den_pair ((A B class)) #"is_set A ∧ is_set B → den (pair A B) = B"
			(proof
				(in #"(is_set A ∧ is_set B) ∧ (pair A B = pair a b ∧ u ∈_class b) → u ∈_class B"
					(mpbird (Lsyl bCEval (Lsyl anr (pair_injd anll anlr (La1i set_is_set) (La1i set_is_set) anrl))) anrr))
				(ha #"a = A → (∃ b (pair A B = pair a b ∧ u ∈_class b) ↔ ∃ b (pair A B = pair A b ∧ u ∈_class b))" (by congr))
				(hb #"b = B → ((pair A B = pair A b ∧ u ∈_class b) ↔ (pair A B = pair A B ∧ u ∈_class B))" (by congr))
				(!! iald u (bitrd (La1i (!! mBeta z (!! exeqd a (!! exeqd b (aneq2d mem_at)))))
					(ibid (Lcom12 (!! eex a (!! eex b (expcom in))))
						(exp (!! with a anll (!! with b anlr (iand (La1i mEqId) anr) hb) ha)))))))
		(theorem F num_eq ((A B class)) #"A = B → num A = num B" '(!! mAbsCond z (!! exeqd a (!! exeqd b (aneq1d Teqeq1)))))
		(theorem F den_eq ((A B class)) #"A = B → den A = den B" '(!! mAbsCond z (!! exeqd a (!! exeqd b (aneq1d Teqeq1)))))
		(define F (congr-lemmas F '((same_frac 4 #true) (least_frac 4 #true))))
		(theorem F is_set_eq ((A B class)) #"A = B → (is_set A ↔ is_set B)" '(!! exeqd a Teqeq2))
		(theorem F pairs_set ((A B class)) #"is_set A ∧ is_set B → is_set (pair A B)" '(pair_setd anl anr))
		(theorem F least_parts ((A B C D class)) #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ least_frac A B C D → is_set (frac A B) ∧ (pNat (num (frac A B)) ∧ pNat (den (frac A B)) ∧ ¬ den (frac A B) = mz ∧ frac A B = frac (num (frac A B)) (den (frac A B)))"
			(proof
				(s #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ least_frac A B C D → same_frac A B C D" (Lsyl least_same anr))
				(f #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ least_frac A B C D → frac A B = pair C D" (imp frac_least))
				(sets #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ least_frac A B C D → is_set C ∧ is_set D"
					(iand (Lsyl nat_is_set (Lsyl same_num s)) (Lsyl nat_is_set (Lsyl same_den s))))
				(n #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ least_frac A B C D → num (frac A B) = C" (mEqTrd (Lsyl num_eq f) (Lsyl num_pair sets)))
				(d #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ least_frac A B C D → den (frac A B) = D" (mEqTrd (Lsyl den_eq f) (Lsyl den_pair sets)))
				(same #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ least_frac A B C D → same_frac A B (num (frac A B)) (den (frac A B))"
					(mpbird (Lsyl congr_same_frac (iand (La1i mEqId) (iand (La1i mEqId) (iand n d)))) s))
				(iand (mpbird (Lsyl is_set_eq f) (Lsyl pairs_set sets))
					(iand (Lsyl anl same) (cross_frac (Lsyl anll anl) (Lsyl anlr anl) (Lsyl anr anl) (Lsyl same_num same) (Lsyl same_den same) (Lsyl same_ne same) (Lsyl same_mul same))))))
		(theorem F frac_parts ((A B class)) #"pNat A ∧ pNat B ∧ ¬ B = mz → is_set (frac A B) ∧ (pNat (num (frac A B)) ∧ pNat (den (frac A B)) ∧ ¬ den (frac A B) = mz ∧ frac A B = frac (num (frac A B)) (den (frac A B)))"
			'(Lmpd (!! least_frac_exists c d) (Lcom12 (!! eex c (!! eex d (expcom least_parts))))))
		(theorem F rat_at ((x set) (bound a b set)) #"x ∈_class rat ↔ ∃ a ∃ b (pNat a ∧ pNat b ∧ ¬ b = mz ∧ x = frac a b)"
			'(!! mBeta y (!! exeqd a (!! exeqd b (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(theorem F frac_eqs ((A B C D class)) #"A = C ∧ B = D → frac A B = frac C D"
			(proof (s #"A = C ∧ B = D → frac A B = frac C D" (by congr)) s))
		(theorem F frac_at ((A B class) (x set)) #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ x = frac A B → x ∈_class rat"
			(proof
				(ha #"a = A → (∃ b (pNat a ∧ pNat b ∧ ¬ b = mz ∧ x = frac a b) ↔ ∃ b (pNat A ∧ pNat b ∧ ¬ b = mz ∧ x = frac A b))" (by congr))
				(hb #"b = B → ((pNat A ∧ pNat b ∧ ¬ b = mz ∧ x = frac A b) ↔ (pNat A ∧ pNat B ∧ ¬ B = mz ∧ x = frac A B))" (by congr))
				(Lsyl (bi2i (!! rat_at a b)) (!! with a (Lsyl nat_is_set (Lsyl anll anl)) (!! with b (Lsyl nat_is_set (Lsyl anlr anl)) Lid hb) ha))))
		(theorem F pub frac_in_rat ((A B class)) #"pNat A ∧ pNat B ∧ ¬ B = mz → frac A B ∈ rat"
			'(Lmpd (Lsyl anl frac_parts) (!! eximd x (exp (iand anr frac_at)))))
		(theorem F parts_of ((X A B class)) #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ X = frac A B → pNat (num X) ∧ pNat (den X) ∧ ¬ den X = mz ∧ X = frac (num X) (den X)"
			(proof
				(e #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ X = frac A B → X = frac A B" anr)
				(c #"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ X = frac A B → ((pNat (num X) ∧ pNat (den X) ∧ ¬ den X = mz ∧ X = frac (num X) (den X)) ↔ (pNat (num (frac A B)) ∧ pNat (den (frac A B)) ∧ ¬ den (frac A B) = mz ∧ frac A B = frac (num (frac A B)) (den (frac A B))))" (by congr))
				(mpbird c (Lsyl anr (Lsyl frac_parts anl)))))
		(theorem F set_parts ((x set)) #"x ∈_class rat → pNat (num x) ∧ pNat (den x) ∧ ¬ den x = mz ∧ x = frac (num x) (den x)"
			'(Lsyl (!! eex a (!! eex b parts_of)) (bi1i (!! rat_at a b))))
		(theorem F pub rat_parts ((X class)) #"X ∈ rat → pNat (num X) ∧ pNat (den X) ∧ ¬ den X = mz ∧ X = frac (num X) (den X)"
			(proof
				(c #"x = X → ((pNat (num x) ∧ pNat (den x) ∧ ¬ den x = mz ∧ x = frac (num x) (den x)) ↔ (pNat (num X) ∧ pNat (den X) ∧ ¬ den X = mz ∧ X = frac (num X) (den X)))" (by congr))
				(!! eex x (mpbid (Lsyl c anl) (Lsyl set_parts anr)))))
		(theorem F num_nat ((X class)) #"X ∈ rat → pNat (num X)" '(Lsyl anl (Lsyl anll rat_parts)))
		(theorem F den_nat ((X class)) #"X ∈ rat → pNat (den X)" '(Lsyl anr (Lsyl anll rat_parts)))
		(theorem F den_ne ((X class)) #"X ∈ rat → ¬ den X = mz" '(Lsyl anlr rat_parts))
		(theorem F rat_frac ((X class)) #"X ∈ rat → X = frac (num X) (den X)" '(Lsyl anr rat_parts))
		(theorem F least_of ((X C D class)) #"X ∈ rat ∧ least_frac (num X) (den X) C D → X = pair (num X) (den X) ∧ least_frac (num X) (den X) (num X) (den X)"
			(proof
				(s #"X ∈ rat ∧ least_frac (num X) (den X) C D → same_frac (num X) (den X) C D" (Lsyl least_same anr))
				(sets #"X ∈ rat ∧ least_frac (num X) (den X) C D → is_set C ∧ is_set D"
					(iand (Lsyl nat_is_set (Lsyl same_num s)) (Lsyl nat_is_set (Lsyl same_den s))))
				(f #"X ∈ rat ∧ least_frac (num X) (den X) C D → X = pair C D" (mEqTrd (anwl rat_frac) (sylc frac_least (Lsyl anl (anwl rat_parts)) anr)))
				(n #"X ∈ rat ∧ least_frac (num X) (den X) C D → C = num X" (opsSym (mEqTrd (Lsyl num_eq f) (Lsyl num_pair sets))))
				(d #"X ∈ rat ∧ least_frac (num X) (den X) C D → D = den X" (opsSym (mEqTrd (Lsyl den_eq f) (Lsyl den_pair sets))))
				(iand (mEqTrd f (sylc pair_eq n d)) (mpbid (Lsyl congr_least_frac (iand (La1i mEqId) (iand (La1i mEqId) (iand n d)))) anr))))
		(theorem F pub rat_least ((X class)) #"X ∈ rat → X = pair (num X) (den X) ∧ least_frac (num X) (den X) (num X) (den X)"
			'(Lmpd (Lsyl (!! least_frac_exists c d) (Lsyl anl rat_parts)) (Lcom12 (!! eex c (!! eex d (expcom least_of))))))))
