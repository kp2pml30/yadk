(define-library (model memory exec trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory exec exec) F) model/memory/exec/exec:)
		(prefix (only (logic seq core) F) logic/seq/core:))
	(export F)
	(begin
		(define F (unit "model/memory/exec/trace"))
		(import-unit F model/memory/exec/exec:F)
		(import-unit F logic/seq/core:F)
		(def F thread_trace ((G T S class) (dummy n f i j a b l set)) wff
			#"∃ n ∃ f ((seq_of f n (ex_thread G T) ∧ seq_of S n seq_univ) ∧ ∀ a (a ∈ ex_thread G T → ∃ i bytes_at f i a) ∧ ∀ i ∀ j ∀ a ∀ b (bytes_at f i a ∧ bytes_at f j b → (paLT i j ↔ related (ex_po G) a b)) ∧ ∀ i ∀ a (bytes_at f i a → ∃ l (l = ex_label G a ∧ bytes_at S i l)))")
		(def F runs ((P G class) (dummy t x s set)) wff
			#"∀ t (¬ t = tid_init ∧ ∃ x x ∈ ex_thread G t → ∃ s (pair t s ∈ P ∧ thread_trace G t s))")
		(def F starts_with ((G M class) (dummy x set)) wff #"∀ x (x ∈ ex_init G → value_defined M (ex_loc G x) ∧ ex_val G x = value M (ex_loc G x))")
		(def F runs_from ((P M G class)) wff #"runs P G ∧ starts_with G M")
		(def F seq_prefix ((R S class) (dummy n m i a set)) wff
			#"(∃ n seq_of R n seq_univ ∧ ∃ m seq_of S m seq_univ) ∧ ∀ i ∀ a (bytes_at R i a → bytes_at S i a)")
		(def F prefix_closed ((P class) (dummy t r s set)) wff #"∀ t ∀ r ∀ s (pair t s ∈ P ∧ seq_prefix r s → pair t r ∈ P)")
		(theorem F pub runs_at ((P G class) (t a set) (bound s set))
			#"runs P G → ¬ t = tid_init ∧ a ∈ ex_thread G t → ∃ s (pair t s ∈ P ∧ thread_trace G t s)"
			(proof
				(h #"runs P G → ∀ u (¬ u = tid_init ∧ ∃ x x ∈ ex_thread G u → ∃ s (pair u s ∈ P ∧ thread_trace G u s))" Lid)
				(j #"runs P G → (¬ t = tid_init ∧ ∃ x x ∈ ex_thread G t → ∃ s (pair t s ∈ P ∧ thread_trace G t s))" (by inst h t))
				(i #"a ∈ ex_thread G t → a ∈ ex_thread G t" Lid)
				(e #"a ∈ ex_thread G t → ∃ x x ∈ ex_thread G t" (by exi i a))
				(by taut j e)))
		(theorem F pub runs_empty ((P class)) #"runs P empty_class"
			(proof
				(m #"x ∈ ex_thread empty_class u ↔ x ∈ ex_E empty_class ∧ ex_tid empty_class x = u" in_ex_thread)
				(fe #"ex_E empty_class = empty_class" field_empty)
				(c #"ex_E empty_class = empty_class → (x ∈ ex_E empty_class ↔ x ∈ empty_class)" (by congr))
				(ne #"¬ x ∈ empty_class" in_empty)
				(k #"x ∈ ex_thread empty_class u → ∃ s (pair u s ∈ P ∧ thread_trace empty_class u s)" (by taut m fe c ne))
				(e #"∃ x x ∈ ex_thread empty_class u → ∃ s (pair u s ∈ P ∧ thread_trace empty_class u s)" (!! eex x k))
				(g #"¬ u = tid_init ∧ ∃ x x ∈ ex_thread empty_class u → ∃ s (pair u s ∈ P ∧ thread_trace empty_class u s)" (by taut e))
				(!! ax_gen u g)))
		(theorem F pub starts_with_at ((G M class) (a set)) #"starts_with G M → a ∈ ex_init G → value_defined M (ex_loc G a) ∧ ex_val G a = value M (ex_loc G a)"
			(proof (by inst (starts_with G M) a)))
		(theorem F pub runs_from_empty ((P M class)) #"runs_from P M empty_class"
			(proof
				(r #"runs P empty_class" runs_empty)
				(n #"¬ x ∈ ex_init empty_class" thread_none)
				(k #"x ∈ ex_init empty_class → value_defined M (ex_loc empty_class x) ∧ ex_val empty_class x = value M (ex_loc empty_class x)" (by taut n))
				(s #"starts_with empty_class M" (!! ax_gen x k))
				(by taut (runs_from P M empty_class) r s)))
		(theorem F pub prefix_closed_at ((P class) (t r s set)) #"prefix_closed P → pair t s ∈ P ∧ seq_prefix r s → pair t r ∈ P"
			(proof (by inst (prefix_closed P) t r s)))))
