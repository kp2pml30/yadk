(define-library (model yair raw tracethread)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw order) F) model/yair/raw/order:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/tracethread"))
		(import-unit F model/yair/raw/order:F)
		(theorem F yc_trace_thread ((P L M G class) (t b set) (bound s set))
			#"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∃ s ym_thread_at P L (ym_ever G M) G t b s"
			(proof
				(h #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ u (¬ u = tid_init ∧ (∃ y y ∈ ex_thread G u) → ∃ v pair u v ∈ adjoin_class empty_class (pair t b)) ∧ ∀ u ∀ v (pair u v ∈ adjoin_class empty_class (pair t b) → ¬ u = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G u v s)" (!! yq_runs_threads u y v s))
				(f #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → ∀ u ∀ v (pair u v ∈ adjoin_class empty_class (pair t b) → ¬ u = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G u v s)" (by taut h))
				(g #"ym_runs P L (adjoin_class empty_class (pair t b)) M G → (pair t b ∈ adjoin_class empty_class (pair t b) → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s)" (by inst f t b))
				(m #"pair t b ∈ adjoin_class empty_class (pair t b) ↔ pair t b = pair t b" yq_only_pair)
				(e #"pair t b = pair t b" mEqId)
				(by taut g m e)))
	))
