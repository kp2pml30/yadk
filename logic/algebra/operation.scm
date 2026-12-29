(define-library (logic algebra operation)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic algebra pair) F) logic/algebra/pair:))
	(export F)
	(begin
		(define F (unit "logic/algebra/operation"))
		(import-unit F logic/algebra/pair:F)
		(def F op ((F A B class) (dummy c z set)) class #"{z | ∃ c (pair (pair A B) c ∈ F ∧ z ∈_set c)}")
		(def F op_defined ((F A B class) (dummy c set)) wff #"∃! c pair (pair A B) c ∈ F")
		(def F commutative ((C F class) (dummy x y set)) wff #"∀ x ∀ y (x ∈ C ∧ y ∈ C → op F x y = op F y x)")
		(def F operation ((bound x y set) (C class) (V (class x y)) (dummy p set)) class
			#"{p | ∃ x ∃ y (x ∈ C ∧ y ∈ C ∧ p = pair (pair x y) V)}")
		(theorem F pair_setd ((G wff) (A B class) (ha #"G → is_set A") (hb #"G → is_set B")) #"G → is_set (pair A B)"
			'(!! opsUse a ha (!! opsUse b (anwl hb) (!! opsUse p (La1i orderedPairExists)
				(Lsyl (!! iex p) (mEqTrd (Lsyl (bi1i pair_op) anr) (sylc pair_eq anllr anlr)))))))
		(theorem F in_operation ((bound x y set) (C Q class) (V (class x y)))
			#"is_set Q → (Q ∈ operation x y C V ↔ ∃ x ∃ y (x ∈ C ∧ y ∈ C ∧ Q = pair (pair x y) V))"
			(proof
				(at #"q = Q → (q ∈ operation x y C V ↔ ∃ x ∃ y (x ∈ C ∧ y ∈ C ∧ Q = pair (pair x y) V))"
					(bitrd (La1i set_mem) (bitrd (La1i (!! mBeta p (!! exeqd x (!! exeqd y (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
						(!! exeqd x (!! exeqd y (aneq2d Teqeq1))))))
				(!! eex q (bitr3d (ibid mem_eq1 (Lsyl mem_eq1 Teqcom)) at))))
		(theorem F entry ((bound x y set) (c set) (C A B W class) (V (class x y))
				(k #"x ∈ C ∧ y ∈ C → V ∈ C") (h #"x = A ∧ y = B → V = W"))
			#"A ∈ C ∧ B ∈ C → (pair (pair A B) c ∈ operation x y C V ↔ c = W)"
			(proof
				(sa #"A ∈ C ∧ B ∈ C → is_set A" (Lsyl mem_is_set anl))
				(sb #"A ∈ C ∧ B ∈ C → is_set B" (Lsyl mem_is_set anr))
				(parts #"(A ∈ C ∧ B ∈ C) ∧ (x ∈ C ∧ y ∈ C ∧ pair (pair A B) c = pair (pair x y) V) → pair A B = pair x y ∧ c = V"
					(pair_injd (anwl (pair_setd sa sb)) (La1i set_is_set) (La1i (pair_is_set set_is_set set_is_set))
						(Lsyl mem_is_set (Lsyl k anrl)) anrr))
				(same #"(A ∈ C ∧ B ∈ C) ∧ (x ∈ C ∧ y ∈ C ∧ pair (pair A B) c = pair (pair x y) V) → A = x ∧ B = y"
					(pair_injd (anwl sa) (anwl sb) (La1i set_is_set) (La1i set_is_set) (anld parts)))
				(bitrd (Lsyl (!! in_operation x y) (pair_setd (pair_setd sa sb) (La1i set_is_set)))
					(ibid
						(Lcom12 (!! eex x (!! eex y (expcom
							(mEqTrd (anrd parts) (Lsyl h (iand (opsSym (anld same)) (opsSym (anrd same)))))))))
						(exp (Lmpd (anwl sa) (!! eximd x (exp (Lmpd (anwll sb) (!! eximd y (exp
							(iand (iand (sylc mem_eq1 (opsSym anlr) (Lsyl anl an3l)) (sylc mem_eq1 (opsSym anr) (Lsyl anr an3l)))
								(sylc pair_eq (sylc pair_eq (opsSym anlr) (opsSym anr))
									(mEqTrd anllr (opsSym (Lsyl h (iand anlr anr)))))))))))))))))
		# The class of the members of the 1 set that is W, is W
		(theorem F the_set ((bound c z set) (W class)) #"is_set W → {z | ∃ c (c = W ∧ z ∈_set c)} = W"
			(proof
				(at #"c = W → (u ∈_set c ↔ u ∈_class W)" (bitrd (La1i (bicom mMember)) (!! eal u)))
				(!! iald u (bitrd (La1i (!! mBeta z (!! exeqd c (aneq2d elemEq))))
					(ibid (La1i (!! eex c (mpbid (Lsyl at anl) anr)))
						(exp (Lmpd anl (!! eximd c (exp (iand anr (mpbird (Lsyl at anr) anlr)))))))))))
		(theorem F operation_in ((bound x y set) (C A B W class) (V (class x y))
				(k #"x ∈ C ∧ y ∈ C → V ∈ C") (h #"x = A ∧ y = B → V = W"))
			#"A ∈ C ∧ B ∈ C → W ∈ C"
			'(!! opsUse x (Lsyl mem_is_set anl) (!! opsUse y (Lsyl mem_is_set (Lsyl anr anl))
				(sylc mem_eq1 (Lsyl h (iand anlr anr))
					(Lsyl k (iand (sylc mem_eq1 (opsSym anlr) (Lsyl anl anll)) (sylc mem_eq1 (opsSym anr) (Lsyl anr anll))))))))
		(theorem F pub op_operation ((bound x y set) (C A B W class) (V (class x y))
				(k #"x ∈ C ∧ y ∈ C → V ∈ C") (h #"x = A ∧ y = B → V = W"))
			#"A ∈ C ∧ B ∈ C → op (operation x y C V) A B = W"
			(proof
				(mEqTrd (!! mAbsCond z (!! exeqd c (aneq1d (!! entry x y k h)))) (Lsyl (!! the_set c z) (Lsyl mem_is_set (!! operation_in x y k h))))))
		(theorem F mem_congr ((A B C class)) #"A = B → (A ∈ C ↔ B ∈ C)" '(ibid mem_eq1 (Lsyl mem_eq1 Teqcom)))
		(theorem F op_eq ((F A B C D class)) #"A = C → B = D → op F A B = op F C D"
			'(exp (!! mAbsCond z (!! exeqd c (aneq1d (Lsyl mem_congr (Lsyl pair_eq1 (sylc pair_eq anl anr))))))))
		# What holds of all sets, holds of a member of a class
		(theorem F spec ((bound x set) (G q wff) (p (wff x)) (A C class) (m #"G → A ∈ C") (a #"G → ∀ x p") (h #"x = A → (p ↔ q)")) #"G → q"
			'(!! opsUse x (Lsyl mem_is_set m) (mpbid (Lsyl h anr) (Lsyl (!! eal x) (anwl a)))))
		(theorem F pub commutative_at ((C F A B class)) #"commutative C F → A ∈ C ∧ B ∈ C → op F A B = op F B A"
			(proof
				(all #"commutative C F ∧ (A ∈ C ∧ B ∈ C) → (A ∈ C ∧ B ∈ C → op F A B = op F B A)"
					(!! spec y anrr (!! spec x anrl anl
						(!! aleqd y (imeqd (aneq1d mem_congr) (Teqeqd (sylc op_eq Lid (La1i mEqId)) (sylc op_eq (La1i mEqId) Lid)))))
						(imeqd (aneq2d mem_congr) (Teqeqd (sylc op_eq (La1i mEqId) Lid) (sylc op_eq Lid (La1i mEqId))))))
				(exp (Lmpd anr all))))
		(theorem F pub operation_defined ((bound x y set) (C A B W class) (V (class x y))
				(k #"x ∈ C ∧ y ∈ C → V ∈ C") (h #"x = A ∧ y = B → V = W"))
			#"A ∈ C ∧ B ∈ C → op_defined (operation x y C V) A B"
			(proof
				(is #"(A ∈ C ∧ B ∈ C) ∧ w = W → (pair (pair A B) c ∈ operation x y C V ↔ c =s w)"
					(bitrd (anwl (!! entry x y k h)) (bitrd (Lsyl Teqeq2 (opsSym anr)) (La1i mSetEq))))
				(Lmpd (Lsyl mem_is_set (!! operation_in x y k h)) (!! eximd w (exp (!! iald c is))))))
		(theorem F pub op_result ((F A B class)) #"op_defined F A B → pair (pair A B) (op F A B) ∈ F"
			(proof
				(at #"∀ c (pair (pair A B) c ∈ F ↔ c =s w) → op F A B = w"
					(mEqTrd (!! mAbsCond z (!! exeqd e (aneq1d (!! get c (bi1d (bieqd (Lsyl mem_congr (sylc pair_eq (La1i mEqId) (bi2i mSetEq))) (bitrd eqeq1 (La1i (bicom mSetEq)))))))))
						(La1i (ax_mp set_is_set (!! the_set e z)))))
				(!! eex w (mpbird (Lsyl mem_congr (sylc pair_eq (La1i mEqId) at))
					(!! get c (exp (mpbid (Lsyl mem_congr (sylc pair_eq (La1i mEqId) (Lsyl (bi2i mSetEq) anl))) (mpbird anr anl))))))))))
