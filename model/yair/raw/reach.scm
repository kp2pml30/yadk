(define-library (model yair raw reach)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw thread) F) model/yair/raw/thread:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/reach"))
		(import-unit F model/yair/raw/thread:F)
		(theorem F pub ym_at_start ((P L M B class) (s k set)) #"pr B (pr mz k) ∈ P ∧ s = ym_start k → ym_at P L M B s"
			(proof
				(r #"reaches (ym_step P L M) s s" reaches_refl)
				(b #"pr B (pr mz k) ∈ P ∧ s = ym_start k → pr B (pr mz k) ∈ P ∧ s = ym_start k ∧ reaches (ym_step P L M) s s" (by taut r))
				(e #"pr B (pr mz k) ∈ P ∧ s = ym_start k → ∃ u (pr B (pr mz k) ∈ P ∧ u = ym_start k ∧ reaches (ym_step P L M) u s)" (by exi b s))
				(by exi e k)))
		(theorem F pub ym_at_step ((P L M B class) (s u set)) #"ym_at P L M B s ∧ related (ym_step P L M) s u → ym_at P L M B u"
			(proof
				(r #"reaches (ym_step P L M) v s ∧ related (ym_step P L M) s u → reaches (ym_step P L M) v u" reaches_step)
				(b #"(pr B (pr mz k) ∈ P ∧ v = ym_start k ∧ reaches (ym_step P L M) v s) ∧ related (ym_step P L M) s u → pr B (pr mz k) ∈ P ∧ v = ym_start k ∧ reaches (ym_step P L M) v u" (by taut r))
				(c #"(pr B (pr mz k) ∈ P ∧ v = ym_start k ∧ reaches (ym_step P L M) v s) ∧ related (ym_step P L M) s u → ∃ w (pr B (pr mz k) ∈ P ∧ w = ym_start k ∧ reaches (ym_step P L M) w u)" (by exi b v))
				(d #"(pr B (pr mz k) ∈ P ∧ v = ym_start k ∧ reaches (ym_step P L M) v s) ∧ related (ym_step P L M) s u → ym_at P L M B u" (by exi c k))
				(e #"(pr B (pr mz k) ∈ P ∧ v = ym_start k ∧ reaches (ym_step P L M) v s) → related (ym_step P L M) s u → ym_at P L M B u" (by taut d))
				(f #"∃ v (pr B (pr mz k) ∈ P ∧ v = ym_start k ∧ reaches (ym_step P L M) v s) → related (ym_step P L M) s u → ym_at P L M B u" (!! eex v e))
				(g #"ym_at P L M B s → related (ym_step P L M) s u → ym_at P L M B u" (!! eex k f))
				(by taut g)))
		(theorem F pub ym_at_induction ((P L M B Q class) (s set) (bound k u x y set))
			#"∀ k ∀ u (pr B (pr mz k) ∈ P ∧ u = ym_start k → u ∈ Q) → ∀ x ∀ y (x ∈ Q ∧ related (ym_step P L M) x y → y ∈ Q) → ym_at P L M B s → s ∈ Q"
			(proof
				(h #"∀ k ∀ u (pr B (pr mz k) ∈ P ∧ u = ym_start k → u ∈ Q) → ∀ k ∀ u (pr B (pr mz k) ∈ P ∧ u = ym_start k → u ∈ Q)" Lid)
				(a #"∀ k ∀ u (pr B (pr mz k) ∈ P ∧ u = ym_start k → u ∈ Q) → (pr B (pr mz j) ∈ P ∧ v = ym_start j → v ∈ Q)" (by inst h j v))
				(r #"v ∈ Q → ∀ x ∀ y (x ∈ Q ∧ related (ym_step P L M) x y → y ∈ Q) → reaches (ym_step P L M) v s → s ∈ Q" (!! reaches_induction x y))
				(b #"(pr B (pr mz j) ∈ P ∧ v = ym_start j ∧ reaches (ym_step P L M) v s) → ∀ k ∀ u (pr B (pr mz k) ∈ P ∧ u = ym_start k → u ∈ Q) → ∀ x ∀ y (x ∈ Q ∧ related (ym_step P L M) x y → y ∈ Q) → s ∈ Q" (by taut a r))
				(c #"∃ v (pr B (pr mz j) ∈ P ∧ v = ym_start j ∧ reaches (ym_step P L M) v s) → ∀ k ∀ u (pr B (pr mz k) ∈ P ∧ u = ym_start k → u ∈ Q) → ∀ x ∀ y (x ∈ Q ∧ related (ym_step P L M) x y → y ∈ Q) → s ∈ Q" (!! eex v b))
				(d #"ym_at P L M B s → ∀ k ∀ u (pr B (pr mz k) ∈ P ∧ u = ym_start k → u ∈ Q) → ∀ x ∀ y (x ∈ Q ∧ related (ym_step P L M) x y → y ∈ Q) → s ∈ Q" (!! eex j c))
				(by taut d)))))
