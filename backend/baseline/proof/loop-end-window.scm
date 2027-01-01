(define-library (backend baseline proof loop-end-window)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw changes) F) model/yair/raw/changes:)
		(prefix (only (logic relation basic) F) logic/relation/basic:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-end-window"))
		(import-unit F model/yair/raw/changes:F)
		(import-unit F logic/relation/basic:F)

		(def F lce_window ((M H P class) (dummy a b set)) class
			#"relation a b ((pNat a ∧ (¬ paLT a H ∧ paLT a P)) ∧ pr a b ∈ M)")
		(theorem F pub lce_window_sub ((M H P class)) #"lce_window M H P ⊆ M"
			'(ax_mp tru (!! relation_sub a b anrr)))
		(theorem F pub lce_window_set ((M H P class)) #"is_set M → is_set (lce_window M H P)"
			'(Lmpd (La1i lce_window_sub) sub_is_set))
		(theorem F pub lce_window_at ((M H P class) (a b set))
			#"pr a b ∈ lce_window M H P ↔ (pNat a ∧ (¬ paLT a H ∧ paLT a P)) ∧ pr a b ∈ M"
			(proof
				(c #"x = a ∧ y = b → ((pNat x ∧ (¬ paLT x H ∧ paLT x P)) ∧ pr x y ∈ M ↔ (pNat a ∧ (¬ paLT a H ∧ paLT a P)) ∧ pr a b ∈ M)" (by congr anl anr))
				(!! related_relation x y c)))
		(theorem F lce_window_nat ((M H P A class) (b set))
			#"pNat A → (pr A b ∈ lce_window M H P ↔ (¬ paLT A H ∧ paLT A P) ∧ pr A b ∈ M)"
			(proof
				(m #"pr a b ∈ lce_window M H P ↔ (pNat a ∧ (¬ paLT a H ∧ paLT a P)) ∧ pr a b ∈ M" lce_window_at)
				(c #"a = A → (pr a b ∈ lce_window M H P ↔ pr A b ∈ lce_window M H P)" (by congr))
				(d #"a = A → ((¬ paLT a H ∧ paLT a P) ∧ pr a b ∈ M ↔ (¬ paLT A H ∧ paLT A P) ∧ pr A b ∈ M)" (by congr))
				(n #"finiteNat a → pNat a" indNatCv)
				(h #"pNat A ∧ (finiteNat a ∧ a = A) → (pr A b ∈ lce_window M H P ↔ (¬ paLT A H ∧ paLT A P) ∧ pr A b ∈ M)" (by taut m c d n))
				(!! opsUseNat a Lid h)))
		(theorem F pub lce_window_shift ((M H P K class) (i b set))
			#"(pNat H ∧ pNat K) ∧ P = pAdd H K → pNat i → (pr (pAdd H i) b ∈ lce_window M H P ↔ word_below K i ∧ pr (pAdd H i) b ∈ M)"
			(proof
				(lo #"pNat H ∧ pNat i → ¬ paLT (pAdd H i) H" (by lia))
				(f #"(pNat H ∧ pNat K) ∧ pNat i → paLT (pAdd H i) (pAdd H K) → paLT i K" (by lia :cert ((0 1))))
				(g #"(pNat H ∧ pNat K) ∧ pNat i → paLT i K → paLT (pAdd H i) (pAdd H K)" (by lia :cert ((0 1))))
				(c #"P = pAdd H K → (paLT (pAdd H i) P ↔ paLT (pAdd H i) (pAdd H K))" ordLtCongR)
				(n #"pNat i → finiteNat i" yi_fin)
				(w #"word_below K i ↔ finiteNat i ∧ paLT i K" Lbiid)
				(d #"((pNat H ∧ pNat K) ∧ P = pAdd H K) ∧ pNat i → ((¬ paLT (pAdd H i) H ∧ paLT (pAdd H i) P) ↔ word_below K i)" (by taut lo f g c n w))
				(exp (bitrd (Lsyl lce_window_nat (sylc pAddNat (Lsyl anl anll) anr)) (aneq1d d)))))
	))
