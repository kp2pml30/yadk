(define-library (logic rat algebra)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (logic rat rational) F) logic/rat/rational:))
	(export F)
	(begin
		(define F (unit "logic/rat/algebra"))
		(import-unit F logic/rat/rational:F)
		(def F add_rat ((dummy x y set)) class
			#"operation x y rat (frac (pAdd (pMul (num x) (den y)) (pMul (num y) (den x))) (pMul (den x) (den y)))")
		(def F mul_rat ((dummy x y set)) class #"operation x y rat (frac (pMul (num x) (num y)) (pMul (den x) (den y)))")
		(def F of_nat_rat ((N class)) class #"frac N (ms mz)")
		(define F (congr-lemmas F '((frac 2 #false) (num 1 #false) (den 1 #false))))
		# The value of a sum and of a product
		(theorem F sum_in ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → frac (pAdd (pMul (num X) (den Y)) (pMul (num Y) (den X))) (pMul (den X) (den Y)) ∈ rat"
			'(Lsyl frac_in_rat (iand (iand
					(sylc pAddNat (sylc pMulNat (Lsyl num_nat anl) (Lsyl den_nat anr)) (sylc pMulNat (Lsyl num_nat anr) (Lsyl den_nat anl)))
					(sylc pMulNat (Lsyl den_nat anl) (Lsyl den_nat anr)))
				(mul_ne (Lsyl den_nat anl) (Lsyl den_ne anl) (Lsyl den_nat anr) (Lsyl den_ne anr)))))
		(theorem F product_in ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → frac (pMul (num X) (num Y)) (pMul (den X) (den Y)) ∈ rat"
			'(Lsyl frac_in_rat (iand (iand
					(sylc pMulNat (Lsyl num_nat anl) (Lsyl num_nat anr)) (sylc pMulNat (Lsyl den_nat anl) (Lsyl den_nat anr)))
				(mul_ne (Lsyl den_nat anl) (Lsyl den_ne anl) (Lsyl den_nat anr) (Lsyl den_ne anr)))))
		(theorem F sum_eq ((X Y Z W class)) #"X = Z ∧ Y = W → frac (pAdd (pMul (num X) (den Y)) (pMul (num Y) (den X))) (pMul (den X) (den Y)) = frac (pAdd (pMul (num Z) (den W)) (pMul (num W) (den Z))) (pMul (den Z) (den W))"
			(proof (s #"X = Z ∧ Y = W → frac (pAdd (pMul (num X) (den Y)) (pMul (num Y) (den X))) (pMul (den X) (den Y)) = frac (pAdd (pMul (num Z) (den W)) (pMul (num W) (den Z))) (pMul (den Z) (den W))" (by congr)) s))
		(theorem F product_eq ((X Y Z W class)) #"X = Z ∧ Y = W → frac (pMul (num X) (num Y)) (pMul (den X) (den Y)) = frac (pMul (num Z) (num W)) (pMul (den Z) (den W))"
			(proof (s #"X = Z ∧ Y = W → frac (pMul (num X) (num Y)) (pMul (den X) (den Y)) = frac (pMul (num Z) (num W)) (pMul (den Z) (den W))" (by congr)) s))
		(theorem F op_add_rat ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → op add_rat X Y = frac (pAdd (pMul (num X) (den Y)) (pMul (num Y) (den X))) (pMul (den X) (den Y))"
			'(!! op_operation x y sum_in sum_eq))
		(theorem F op_mul_rat ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → op mul_rat X Y = frac (pMul (num X) (num Y)) (pMul (den X) (den Y))"
			'(!! op_operation x y product_in product_eq))
		(theorem F add_defined_rat ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → op_defined add_rat X Y" '(!! operation_defined x y sum_in sum_eq))
		(theorem F mul_defined_rat ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → op_defined mul_rat X Y" '(!! operation_defined x y product_in product_eq))
		(theorem F add_closed_rat ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → op add_rat X Y ∈ rat" '(mpbird (Lsyl mem_congr op_add_rat) sum_in))
		(theorem F mul_closed_rat ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → op mul_rat X Y ∈ rat" '(mpbird (Lsyl mem_congr op_mul_rat) product_in))
		# E and F below: a fraction and its least form are the same
		(theorem F frac_addd ((G wff) (A B C D class) (a #"G → pNat A") (b #"G → pNat B") (nb #"G → ¬ B = mz") (c #"G → pNat C") (d #"G → pNat D") (nd #"G → ¬ D = mz"))
			#"G → op add_rat (frac A B) (frac C D) = frac (pAdd (pMul A D) (pMul C B)) (pMul B D)"
			(proof
				(x #"G → pNat (num (frac A B)) ∧ pNat (den (frac A B)) ∧ ¬ den (frac A B) = mz ∧ frac A B = frac (num (frac A B)) (den (frac A B))" (Lsyl anr (Lsyl frac_parts (iand (iand a b) nb))))
				(y #"G → pNat (num (frac C D)) ∧ pNat (den (frac C D)) ∧ ¬ den (frac C D) = mz ∧ frac C D = frac (num (frac C D)) (den (frac C D))" (Lsyl anr (Lsyl frac_parts (iand (iand c d) nd))))
				(p #"G → pNat (num (frac A B))" (Lsyl anl (Lsyl anll x)))
				(q #"G → pNat (den (frac A B))" (Lsyl anr (Lsyl anll x)))
				(r #"G → pNat (num (frac C D))" (Lsyl anl (Lsyl anll y)))
				(s #"G → pNat (den (frac C D))" (Lsyl anr (Lsyl anll y)))
				(e #"G → pMul A (den (frac A B)) = pMul (num (frac A B)) B" (frac_same a b nb p q (Lsyl anlr x) (Lsyl anr x)))
				(f #"G → pMul C (den (frac C D)) = pMul (num (frac C D)) D" (frac_same c d nd r s (Lsyl anlr y) (Lsyl anr y)))
				(s1 #"G → pMul (pAdd (pMul (num (frac A B)) (den (frac C D))) (pMul (num (frac C D)) (den (frac A B)))) (pMul B D) = pAdd (pMul (pMul (num (frac A B)) B) (pMul (den (frac C D)) D)) (pMul (pMul (num (frac C D)) D) (pMul (den (frac A B)) B))" (by poly))
				(s2 #"G → pAdd (pMul (pMul A (den (frac A B))) (pMul (den (frac C D)) D)) (pMul (pMul C (den (frac C D))) (pMul (den (frac A B)) B)) = pMul (pAdd (pMul A D) (pMul C B)) (pMul (den (frac A B)) (den (frac C D)))" (by poly))
				(mEqTrd (Lsyl op_add_rat (iand (Lsyl frac_in_rat (iand (iand a b) nb)) (Lsyl frac_in_rat (iand (iand c d) nd))))
					(cross_frac (sylc pAddNat (sylc pMulNat p s) (sylc pMulNat r q)) (sylc pMulNat q s) (mul_ne q (Lsyl anlr x) s (Lsyl anlr y))
						(sylc pAddNat (sylc pMulNat a d) (sylc pMulNat c b)) (sylc pMulNat b d) (mul_ne b nb d nd)
						(mEqTrd s1 (mEqTrd (sylc pAddEq (Lsyl Tmuleq1 (opsSym e)) (Lsyl Tmuleq1 (opsSym f))) s2))))))
		(theorem F frac_muld ((G wff) (A B C D class) (a #"G → pNat A") (b #"G → pNat B") (nb #"G → ¬ B = mz") (c #"G → pNat C") (d #"G → pNat D") (nd #"G → ¬ D = mz"))
			#"G → op mul_rat (frac A B) (frac C D) = frac (pMul A C) (pMul B D)"
			(proof
				(x #"G → pNat (num (frac A B)) ∧ pNat (den (frac A B)) ∧ ¬ den (frac A B) = mz ∧ frac A B = frac (num (frac A B)) (den (frac A B))" (Lsyl anr (Lsyl frac_parts (iand (iand a b) nb))))
				(y #"G → pNat (num (frac C D)) ∧ pNat (den (frac C D)) ∧ ¬ den (frac C D) = mz ∧ frac C D = frac (num (frac C D)) (den (frac C D))" (Lsyl anr (Lsyl frac_parts (iand (iand c d) nd))))
				(p #"G → pNat (num (frac A B))" (Lsyl anl (Lsyl anll x)))
				(q #"G → pNat (den (frac A B))" (Lsyl anr (Lsyl anll x)))
				(r #"G → pNat (num (frac C D))" (Lsyl anl (Lsyl anll y)))
				(s #"G → pNat (den (frac C D))" (Lsyl anr (Lsyl anll y)))
				(e #"G → pMul A (den (frac A B)) = pMul (num (frac A B)) B" (frac_same a b nb p q (Lsyl anlr x) (Lsyl anr x)))
				(f #"G → pMul C (den (frac C D)) = pMul (num (frac C D)) D" (frac_same c d nd r s (Lsyl anlr y) (Lsyl anr y)))
				(s1 #"G → pMul (pMul (num (frac A B)) (num (frac C D))) (pMul B D) = pMul (pMul (num (frac A B)) B) (pMul (num (frac C D)) D)" (by poly))
				(s2 #"G → pMul (pMul A (den (frac A B))) (pMul C (den (frac C D))) = pMul (pMul A C) (pMul (den (frac A B)) (den (frac C D)))" (by poly))
				(mEqTrd (Lsyl op_mul_rat (iand (Lsyl frac_in_rat (iand (iand a b) nb)) (Lsyl frac_in_rat (iand (iand c d) nd))))
					(cross_frac (sylc pMulNat p r) (sylc pMulNat q s) (mul_ne q (Lsyl anlr x) s (Lsyl anlr y))
						(sylc pMulNat a c) (sylc pMulNat b d) (mul_ne b nb d nd)
						(mEqTrd s1 (mEqTrd (sylc pMulEq (opsSym e) (opsSym f)) s2))))))
		(define six '((Lsyl anll anl) (Lsyl anlr anl) (Lsyl anr anl) (Lsyl anll anr) (Lsyl anlr anr) (Lsyl anr anr)))
		(theorem F pub frac_add ((A B C D class))
			#"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ (pNat C ∧ pNat D ∧ ¬ D = mz) → op add_rat (frac A B) (frac C D) = frac (pAdd (pMul A D) (pMul C B)) (pMul B D)" `(frac_addd ,@six))
		(theorem F pub frac_mul ((A B C D class))
			#"(pNat A ∧ pNat B ∧ ¬ B = mz) ∧ (pNat C ∧ pNat D ∧ ¬ D = mz) → op mul_rat (frac A B) (frac C D) = frac (pMul A C) (pMul B D)" `(frac_muld ,@six))
		(theorem F pub of_nat_rat_in ((N class)) #"pNat N → of_nat_rat N ∈ rat" '(Lsyl frac_in_rat (iand (iand Lid (La1i one_nat)) (La1i one_ne))))
		# The laws of 3 fractions
		(theorem F frac_add_assoc ((G wff) (A B C D E H class) (a #"G → pNat A") (b #"G → pNat B") (nb #"G → ¬ B = mz") (c #"G → pNat C") (d #"G → pNat D") (nd #"G → ¬ D = mz") (e #"G → pNat E") (h #"G → pNat H") (nh #"G → ¬ H = mz"))
			#"G → op add_rat (op add_rat (frac A B) (frac C D)) (frac E H) = op add_rat (frac A B) (op add_rat (frac C D) (frac E H))"
			(proof
				(n #"G → pAdd (pMul (pAdd (pMul A D) (pMul C B)) H) (pMul E (pMul B D)) = pAdd (pMul A (pMul D H)) (pMul (pAdd (pMul C H) (pMul E D)) B)" (by poly))
				(m #"G → pMul (pMul B D) H = pMul B (pMul D H)" (by poly))
				(l #"G → op add_rat (op add_rat (frac A B) (frac C D)) (frac E H) = frac (pAdd (pMul (pAdd (pMul A D) (pMul C B)) H) (pMul E (pMul B D))) (pMul (pMul B D) H)"
					(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand (frac_addd a b nb c d nd) (La1i mEqId))))
						(frac_addd (sylc pAddNat (sylc pMulNat a d) (sylc pMulNat c b)) (sylc pMulNat b d) (mul_ne b nb d nd) e h nh)))
				(r #"G → op add_rat (frac A B) (op add_rat (frac C D) (frac E H)) = frac (pAdd (pMul A (pMul D H)) (pMul (pAdd (pMul C H) (pMul E D)) B)) (pMul B (pMul D H))"
					(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand (La1i mEqId) (frac_addd c d nd e h nh))))
						(frac_addd a b nb (sylc pAddNat (sylc pMulNat c h) (sylc pMulNat e d)) (sylc pMulNat d h) (mul_ne d nd h nh))))
				(mEqTrd l (mEqTrd (Lsyl frac_eqs (iand n m)) (opsSym r)))))
		(theorem F frac_mul_assoc ((G wff) (A B C D E H class) (a #"G → pNat A") (b #"G → pNat B") (nb #"G → ¬ B = mz") (c #"G → pNat C") (d #"G → pNat D") (nd #"G → ¬ D = mz") (e #"G → pNat E") (h #"G → pNat H") (nh #"G → ¬ H = mz"))
			#"G → op mul_rat (op mul_rat (frac A B) (frac C D)) (frac E H) = op mul_rat (frac A B) (op mul_rat (frac C D) (frac E H))"
			(proof
				(l #"G → op mul_rat (op mul_rat (frac A B) (frac C D)) (frac E H) = frac (pMul (pMul A C) E) (pMul (pMul B D) H)"
					(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand (frac_muld a b nb c d nd) (La1i mEqId))))
						(frac_muld (sylc pMulNat a c) (sylc pMulNat b d) (mul_ne b nb d nd) e h nh)))
				(r #"G → op mul_rat (frac A B) (op mul_rat (frac C D) (frac E H)) = frac (pMul A (pMul C E)) (pMul B (pMul D H))"
					(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand (La1i mEqId) (frac_muld c d nd e h nh))))
						(frac_muld a b nb (sylc pMulNat c e) (sylc pMulNat d h) (mul_ne d nd h nh))))
				(mEqTrd l (mEqTrd (Lsyl frac_eqs (iand (Dmulass a c e) (Dmulass b d h))) (opsSym r)))))
		(theorem F frac_mul_add ((G wff) (A B C D E H class) (a #"G → pNat A") (b #"G → pNat B") (nb #"G → ¬ B = mz") (c #"G → pNat C") (d #"G → pNat D") (nd #"G → ¬ D = mz") (e #"G → pNat E") (h #"G → pNat H") (nh #"G → ¬ H = mz"))
			#"G → op mul_rat (frac A B) (op add_rat (frac C D) (frac E H)) = op add_rat (op mul_rat (frac A B) (frac C D)) (op mul_rat (frac A B) (frac E H))"
			(proof
				(x #"G → pMul (pMul A (pAdd (pMul C H) (pMul E D))) (pMul (pMul B D) (pMul B H)) = pMul (pAdd (pMul (pMul A C) (pMul B H)) (pMul (pMul A E) (pMul B D))) (pMul B (pMul D H))" (by poly))
				(ch #"G → pNat (pAdd (pMul C H) (pMul E D))" (sylc pAddNat (sylc pMulNat c h) (sylc pMulNat e d)))
				(l #"G → op mul_rat (frac A B) (op add_rat (frac C D) (frac E H)) = frac (pMul A (pAdd (pMul C H) (pMul E D))) (pMul B (pMul D H))"
					(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand (La1i mEqId) (frac_addd c d nd e h nh))))
						(frac_muld a b nb ch (sylc pMulNat d h) (mul_ne d nd h nh))))
				(r #"G → op add_rat (op mul_rat (frac A B) (frac C D)) (op mul_rat (frac A B) (frac E H)) = frac (pAdd (pMul (pMul A C) (pMul B H)) (pMul (pMul A E) (pMul B D))) (pMul (pMul B D) (pMul B H))"
					(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand (frac_muld a b nb c d nd) (frac_muld a b nb e h nh))))
						(frac_addd (sylc pMulNat a c) (sylc pMulNat b d) (mul_ne b nb d nd) (sylc pMulNat a e) (sylc pMulNat b h) (mul_ne b nb h nh))))
				(mEqTrd l (mEqTrd
					(cross_frac (sylc pMulNat a ch) (sylc pMulNat b (sylc pMulNat d h)) (mul_ne b nb (sylc pMulNat d h) (mul_ne d nd h nh))
						(sylc pAddNat (sylc pMulNat (sylc pMulNat a c) (sylc pMulNat b h)) (sylc pMulNat (sylc pMulNat a e) (sylc pMulNat b d)))
						(sylc pMulNat (sylc pMulNat b d) (sylc pMulNat b h)) (mul_ne (sylc pMulNat b d) (mul_ne b nb d nd) (sylc pMulNat b h) (mul_ne b nb h nh)) x)
					(opsSym r)))))
		# For rationals: each is the fraction of its parts
		(define (parts at) (map (λ (lemma) (list 'Lsyl lemma at)) '(num_nat den_nat den_ne)))
		(theorem F add_assoc_rat ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → op add_rat (op add_rat X Y) Z = op add_rat X (op add_rat Y Z)"
			(proof
				(x #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → X = frac (num X) (den X)" (Lsyl rat_frac anll))
				(y #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → Y = frac (num Y) (den Y)" (Lsyl rat_frac anlr))
				(z #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → Z = frac (num Z) (den Z)" (Lsyl rat_frac anr))
				(c #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → (op add_rat (op add_rat X Y) Z = op add_rat X (op add_rat Y Z) ↔ op add_rat (op add_rat (frac (num X) (den X)) (frac (num Y) (den Y))) (frac (num Z) (den Z)) = op add_rat (frac (num X) (den X)) (op add_rat (frac (num Y) (den Y)) (frac (num Z) (den Z))))" (by congr))
				(mpbird c (frac_add_assoc (Lsyl num_nat anll) (Lsyl den_nat anll) (Lsyl den_ne anll) (Lsyl num_nat anlr) (Lsyl den_nat anlr) (Lsyl den_ne anlr) (Lsyl num_nat anr) (Lsyl den_nat anr) (Lsyl den_ne anr)))))
		(theorem F mul_assoc_rat ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → op mul_rat (op mul_rat X Y) Z = op mul_rat X (op mul_rat Y Z)"
			(proof
				(x #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → X = frac (num X) (den X)" (Lsyl rat_frac anll))
				(y #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → Y = frac (num Y) (den Y)" (Lsyl rat_frac anlr))
				(z #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → Z = frac (num Z) (den Z)" (Lsyl rat_frac anr))
				(c #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → (op mul_rat (op mul_rat X Y) Z = op mul_rat X (op mul_rat Y Z) ↔ op mul_rat (op mul_rat (frac (num X) (den X)) (frac (num Y) (den Y))) (frac (num Z) (den Z)) = op mul_rat (frac (num X) (den X)) (op mul_rat (frac (num Y) (den Y)) (frac (num Z) (den Z))))" (by congr))
				(mpbird c (frac_mul_assoc (Lsyl num_nat anll) (Lsyl den_nat anll) (Lsyl den_ne anll) (Lsyl num_nat anlr) (Lsyl den_nat anlr) (Lsyl den_ne anlr) (Lsyl num_nat anr) (Lsyl den_nat anr) (Lsyl den_ne anr)))))
		(theorem F mul_add_rat ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → op mul_rat X (op add_rat Y Z) = op add_rat (op mul_rat X Y) (op mul_rat X Z)"
			(proof
				(x #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → X = frac (num X) (den X)" (Lsyl rat_frac anll))
				(y #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → Y = frac (num Y) (den Y)" (Lsyl rat_frac anlr))
				(z #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → Z = frac (num Z) (den Z)" (Lsyl rat_frac anr))
				(c #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → (op mul_rat X (op add_rat Y Z) = op add_rat (op mul_rat X Y) (op mul_rat X Z) ↔ op mul_rat (frac (num X) (den X)) (op add_rat (frac (num Y) (den Y)) (frac (num Z) (den Z))) = op add_rat (op mul_rat (frac (num X) (den X)) (frac (num Y) (den Y))) (op mul_rat (frac (num X) (den X)) (frac (num Z) (den Z))))" (by congr))
				(mpbird c (frac_mul_add (Lsyl num_nat anll) (Lsyl den_nat anll) (Lsyl den_ne anll) (Lsyl num_nat anlr) (Lsyl den_nat anlr) (Lsyl den_ne anlr) (Lsyl num_nat anr) (Lsyl den_nat anr) (Lsyl den_ne anr)))))
		(define two (append (parts 'anl) (parts 'anr)))
		(theorem F add_comm_rat ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → op add_rat X Y = op add_rat Y X"
			`(mEqTrd op_add_rat (mEqTrd (Lsyl frac_eqs (iand
					(Daddcom (sylc pMulNat ,(list-ref two 0) ,(list-ref two 4)) (sylc pMulNat ,(list-ref two 3) ,(list-ref two 1)))
					(Dmulcom ,(list-ref two 1) ,(list-ref two 4))))
				(opsSym (Lsyl op_add_rat ancom)))))
		(theorem F mul_comm_rat ((X Y class)) #"X ∈ rat ∧ Y ∈ rat → op mul_rat X Y = op mul_rat Y X"
			`(mEqTrd op_mul_rat (mEqTrd (Lsyl frac_eqs (iand (Dmulcom ,(list-ref two 0) ,(list-ref two 3)) (Dmulcom ,(list-ref two 1) ,(list-ref two 4))))
				(opsSym (Lsyl op_mul_rat ancom)))))
		(theorem F add_mul_rat ((X Y Z class)) #"X ∈ rat ∧ Y ∈ rat ∧ Z ∈ rat → op mul_rat (op add_rat X Y) Z = op add_rat (op mul_rat X Z) (op mul_rat Y Z)"
			'(mEqTrd (Lsyl mul_comm_rat (iand (Lsyl add_closed_rat anl) anr)) (mEqTrd (Lsyl mul_add_rat (iand (iand anr anll) anlr))
				(Lsyl congr_op (iand (La1i mEqId) (iand (Lsyl mul_comm_rat (iand anr anll)) (Lsyl mul_comm_rat (iand anr anlr))))))))
		# Units
		(theorem F zero_in_rat () #"of_nat_rat mz ∈ rat" '(ax_mp pZeroNat of_nat_rat_in))
		(theorem F one_in_rat () #"of_nat_rat (ms mz) ∈ rat" '(ax_mp one_nat of_nat_rat_in))
		(theorem F add_zero_rat ((X class)) #"X ∈ rat → op add_rat X (of_nat_rat mz) = X"
			(proof
				(n #"X ∈ rat → pNat (num X)" num_nat)
				(d #"X ∈ rat → pNat (den X)" den_nat)
				(x #"X ∈ rat → X = frac (num X) (den X)" rat_frac)
				(p #"X ∈ rat → pAdd (pMul (num X) (ms mz)) (pMul mz (den X)) = num X" (by poly))
				(q #"X ∈ rat → pMul (den X) (ms mz) = den X" (by poly))
				(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand x (La1i mEqId)))) (mEqTrd (frac_addd num_nat den_nat den_ne (La1i pZeroNat) (La1i one_nat) (La1i one_ne)) (mEqTrd (Lsyl frac_eqs (iand p q)) (opsSym x))))))
		(theorem F mul_one_rat ((X class)) #"X ∈ rat → op mul_rat X (of_nat_rat (ms mz)) = X"
			(proof
				(x #"X ∈ rat → X = frac (num X) (den X)" rat_frac)
				(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand x (La1i mEqId))))
					(mEqTrd (frac_muld num_nat den_nat den_ne (La1i one_nat) (La1i one_nat) (La1i one_ne))
						(mEqTrd (Lsyl frac_eqs (iand (Dmul12 num_nat) (Dmul12 den_nat))) (opsSym x))))))
		(theorem F mul_zero_rat ((X class)) #"X ∈ rat → op mul_rat X (of_nat_rat mz) = of_nat_rat mz"
			(proof
				(n #"X ∈ rat → pNat (num X)" num_nat)
				(d #"X ∈ rat → pNat (den X)" den_nat)
				(x #"X ∈ rat → X = frac (num X) (den X)" rat_frac)
				(p #"X ∈ rat → pMul (pMul (num X) mz) (ms mz) = pMul mz (pMul (den X) (ms mz))" (by poly))
				(mEqTrd (Lsyl congr_op (iand (La1i mEqId) (iand x (La1i mEqId)))) (mEqTrd (frac_muld num_nat den_nat den_ne (La1i pZeroNat) (La1i one_nat) (La1i one_ne))
					(cross_frac (sylc pMulNat n (La1i pZeroNat)) (sylc pMulNat d (La1i one_nat)) (mul_ne d den_ne (La1i one_nat) (La1i one_ne))
						(La1i pZeroNat) (La1i one_nat) (La1i one_ne) p)))))
		(define (flipped comm in law) `(mEqTrd (Lsyl ,comm (iand (La1i ,in) Lid)) ,law))
		(theorem F pub commutative_add_rat () #"commutative rat add_rat" (with-dummies (i j) '(ax_gen (ax_gen add_comm_rat))))
		(theorem F pub commutative_mul_rat () #"commutative rat mul_rat" (with-dummies (i j) '(ax_gen (ax_gen mul_comm_rat))))
		(theorem F pub monoid_add_rat () #"monoid rat add_rat (of_nat_rat mz)"
			(with-dummies (i j k l) `(iani (iani (ax_gen (ax_gen (ax_gen (iand (Lsyl (iand add_defined_rat add_closed_rat) anl) add_assoc_rat)))) zero_in_rat)
				(ax_gen (iand ,(flipped 'add_comm_rat 'zero_in_rat 'add_zero_rat) add_zero_rat)))))
		(theorem F pub monoid_mul_rat () #"monoid rat mul_rat (of_nat_rat (ms mz))"
			(with-dummies (i j k l) `(iani (iani (ax_gen (ax_gen (ax_gen (iand (Lsyl (iand mul_defined_rat mul_closed_rat) anl) mul_assoc_rat)))) one_in_rat)
				(ax_gen (iand ,(flipped 'mul_comm_rat 'one_in_rat 'mul_one_rat) mul_one_rat)))))
		(theorem F pub semiring_rat () #"semiring rat add_rat (of_nat_rat mz) mul_rat (of_nat_rat (ms mz))"
			(with-dummies (i j k) `(iani (iani (iani (iani monoid_add_rat commutative_add_rat) monoid_mul_rat)
					(ax_gen (ax_gen (ax_gen (iand mul_add_rat add_mul_rat)))))
				(ax_gen (iand ,(flipped 'mul_comm_rat 'zero_in_rat 'mul_zero_rat) mul_zero_rat)))))
))
