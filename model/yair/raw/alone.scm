(define-library (model yair raw alone)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw run) F) model/yair/raw/run:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/alone"))
		(import-unit F model/yair/raw/run:F)
		(def F yq_remap ((M Z class) (dummy a v set)) class
			#"relationClass a v (a ∈ Z ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ v = mz)))")
		(def F yq_act ((A M H N J class) (dummy t l o x e d a k set)) wff
			#"∃ t ∃ l ∃ o ∃ x ∃ e ∃ d (A = pair (pair t (pair l (pair o (pair x e)))) d ∧ (((t = kind_fence ∧ (N = M ∧ J = H)) ∨ ∃ a ((l = ym_octet a ∧ (value_defined M a ∧ J = H)) ∧ ((t = kind_read ∧ (bytes_at M a x ∧ N = M)) ∨ (t = kind_write ∧ N = seq_write M a (bytes_one x) u1))) ∨ ∃ a ∃ k ((l = ym_word a k ∧ (ym_mapped M a k ∧ J = H)) ∧ ((t = kind_read ∧ (bytes_slice M a k = mem_raw_le k x ∧ N = M)) ∨ (t = kind_write ∧ N = seq_write M a (mem_raw_le k x) k)))) ∨ ((l = ym_space ∧ J = H) ∧ ((t = kind_read ∧ (x = ym_domain M ∧ N = M)) ∨ (t = kind_write ∧ N = yq_remap M x))) ∨ ((l = ym_io ∧ N = M) ∧ ((t = kind_read ∧ (x = H ∧ J = H)) ∨ (t = kind_write ∧ J = x)))))")
		(def F yq_acts ((S class) (dummy x y i a m h n j set)) class
			#"relation x y (∃ i ∃ a ∃ m ∃ h ∃ n ∃ j ((x = pair i (pair m h) ∧ y = pair (ms i) (pair n j)) ∧ (bytes_at S i a ∧ yq_act a m h n j)))")
		(def F yq_step ((P L class) (dummy x y s m h u n j g d c e w i k v q z set)) class
			#"relation x y (∃ s ∃ m ∃ h ∃ u ∃ n ∃ j (((x = pair s (pair m h) ∧ y = pair u (pair n j)) ∧ related (ym_step P L m) s u) ∧ ∃ w ∃ i ∃ q ∃ z (((∃ g ∃ d ∃ c ∃ e ∃ v ∃ k s = ym_state g d c e v i k) ∧ (∃ g ∃ d ∃ c ∃ e ∃ v ∃ k (u = ym_state g d c e w v k ∧ z = pair v (pair n j)))) ∧ (q = pair i (pair m h) ∧ reaches (yq_acts w) q z))))")
		(def F yq_at ((P L B M class) (s m h set) (dummy k x y set)) wff
			#"∃ k ∃ x ∃ y ((pr B (pr mz k) ∈ P ∧ x = pair (ym_start k) (pair M mz)) ∧ (y = pair s (pair m h) ∧ reaches (yq_step P L) x y))")))
