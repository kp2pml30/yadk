(define-library (model concurrent graph)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(core mm1)
		(prefix (only (model concurrent history) F) model/concurrent/history:)
		(prefix (only (model concurrent marking) F) model/concurrent/marking:))
	(export F)
	(begin
		(define F (unit "model/concurrent/graph"))
		(import-unit F model/concurrent/history:F)
		(import-unit F model/concurrent/marking:F)
		(def F co_rt ((G H class) (dummy a b x y set)) class
			#"relation a b ((a ∈ co_O G ∧ b ∈ co_O G) ∧ (co_done G a ∧ ∀ x ∀ y (related (co_ops G) x a ∧ related (co_ops G) y b → related H x y)))")
		(def F co_linearizable ((G H D I class)) wff #"linearizable (co_O G) (co_rt G H) (co_calls G) (co_rets G) D I")
		(define F (congr-lemmas F '((co_rt 2 #false) (co_linearizable 4 #true))))
		(theorem F pub related_co_rt ((G H class) (a b set) (bound x y set))
			#"related (co_rt G H) a b ↔ (a ∈ co_O G ∧ b ∈ co_O G) ∧ (co_done G a ∧ ∀ x ∀ y (related (co_ops G) x a ∧ related (co_ops G) y b → related H x y))"
			(proof
				(c #"u = a ∧ v = b → ((u ∈ co_O G ∧ v ∈ co_O G) ∧ (co_done G u ∧ ∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y v → related H x y)) ↔ (a ∈ co_O G ∧ b ∈ co_O G) ∧ (co_done G a ∧ ∀ x ∀ y (related (co_ops G) x a ∧ related (co_ops G) y b → related H x y)))"
					(by congr))
				(!! related_relation u v c)))
		(theorem F pub co_rt_irreflexive ((G H class)) #"irreflexive H → irreflexive (co_rt G H)"
			(proof
				(r #"related (co_rt G H) u u ↔ (u ∈ co_O G ∧ u ∈ co_O G) ∧ (co_done G u ∧ ∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y u → related H x y))" (!! related_co_rt x y))
				(io #"u ∈ co_O G ↔ ∃ e (e ∈ ex_E G ∧ related (co_ops G) e u)" (!! in_co_O e))
				(h0 #"∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y u → related H x y) → ∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y u → related H x y)" Lid)
				(h1 #"∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y u → related H x y) → (related (co_ops G) e u ∧ related (co_ops G) e u → related H e e)" (by inst h0 e e))
				(ia #"irreflexive H → ¬ related H e e" irreflexive_at)
				(k #"e ∈ ex_E G ∧ related (co_ops G) e u → ¬ (irreflexive H ∧ ∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y u → related H x y))" (by taut h1 ia))
				(ke #"∃ e (e ∈ ex_E G ∧ related (co_ops G) e u) → ¬ (irreflexive H ∧ ∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y u → related H x y))" (!! eex e k))
				(j #"irreflexive H → ¬ related (co_rt G H) u u" (by taut r io ke))
				(!! iald u j)))
		(theorem F pub co_rt_mono ((G H K class)) #"H ⊆ K → co_rt G H ⊆ co_rt G K"
			(proof
				(r #"related (co_rt G K) u v ↔ (u ∈ co_O G ∧ v ∈ co_O G) ∧ (co_done G u ∧ ∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y v → related K x y))" (!! related_co_rt x y))
				(rs #"H ⊆ K → related H x y → related K x y" related_sub)
				(k #"H ⊆ K → ((related (co_ops G) x u ∧ related (co_ops G) y v → related H x y) → (related (co_ops G) x u ∧ related (co_ops G) y v → related K x y))" (by taut rs))
				(k1 #"H ⊆ K → (∀ y (related (co_ops G) x u ∧ related (co_ops G) y v → related H x y) → ∀ y (related (co_ops G) x u ∧ related (co_ops G) y v → related K x y))" (!! alimd y k))
				(k2 #"H ⊆ K → (∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y v → related H x y) → ∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y v → related K x y))" (!! alimd x k1))
				(h #"H ⊆ K ∧ ((u ∈ co_O G ∧ v ∈ co_O G) ∧ (co_done G u ∧ ∀ x ∀ y (related (co_ops G) x u ∧ related (co_ops G) y v → related H x y))) → related (co_rt G K) u v" (by taut r k2))
				(!! relation_sub u v h)))
		(theorem F pub co_linearizable_weaker ((G H K D I class)) #"H ⊆ K → co_linearizable G K D I → co_linearizable G H D I"
			(proof
				(m #"H ⊆ K → co_rt G H ⊆ co_rt G K" co_rt_mono)
				(rs #"co_rt G H ⊆ co_rt G K → related (co_rt G H) u v → related (co_rt G K) u v" related_sub)
				(k #"H ⊆ K → (related (co_rt G H) u v → related (co_rt G K) u v)" (by taut m rs))
				(ka #"H ⊆ K → ∀ u ∀ v (related (co_rt G H) u v → related (co_rt G K) u v)" (!! iald u (!! iald v k)))
				(lw #"∀ u ∀ v (related (co_rt G H) u v → related (co_rt G K) u v) → linearizable (co_O G) (co_rt G K) (co_calls G) (co_rets G) D I → linearizable (co_O G) (co_rt G H) (co_calls G) (co_rets G) D I" (!! lin_order_weaker u v))
				(by taut (co_linearizable G K D I) (co_linearizable G H D I) ka lw)))
		(theorem F co_O_empty () #"co_O empty_class = empty_class"
			(proof
				(m #"x ∈ co_O empty_class ↔ ∃ e (e ∈ ex_E empty_class ∧ related (co_ops empty_class) e x)" (!! in_co_O e))
				(fe #"ex_E empty_class = empty_class" field_empty)
				(c #"ex_E empty_class = empty_class → (e ∈ ex_E empty_class ↔ e ∈ empty_class)" (by congr))
				(ne #"¬ e ∈ empty_class" in_empty)
				(k #"e ∈ ex_E empty_class ∧ related (co_ops empty_class) e x → ¬ x ∈ co_O empty_class" (by taut fe c ne))
				(kk #"∃ e (e ∈ ex_E empty_class ∧ related (co_ops empty_class) e x) → ¬ x ∈ co_O empty_class" (!! eex e k))
				(nx #"¬ x ∈ empty_class" in_empty)
				(h #"T. → (x ∈ co_O empty_class ↔ x ∈ empty_class)" (by taut m kk nx))
				(ax_mp tru (!! eq_of_mem x h))))
		(theorem F pub co_linearizable_empty ((H D I class)) #"co_linearizable empty_class H D I"
			(proof
				(e #"co_O empty_class = empty_class" co_O_empty)
				(c #"co_O empty_class = empty_class → (linearizable (co_O empty_class) (co_rt empty_class H) (co_calls empty_class) (co_rets empty_class) D I ↔ linearizable empty_class (co_rt empty_class H) (co_calls empty_class) (co_rets empty_class) D I)" (by congr))
				(l #"linearizable empty_class (co_rt empty_class H) (co_calls empty_class) (co_rets empty_class) D I" lin_empty)
				(by taut (co_linearizable empty_class H D I) e c l)))
		(theorem F pub co_linearizable_needs_step ((G H D I class) (a set) (bound p q set))
			#"is_set I → co_linearizable G H D I → a ∈ co_O G ∧ co_done G a → ∃ p ∃ q pair p (pair (pair (value (co_calls G) a) (value (co_rets G) a)) q) ∈ D"
			(proof
				(ln #"is_set I → linearizable (co_O G) (co_rt G H) (co_calls G) (co_rets G) D I → a ∈ co_O G ∧ value_defined (co_rets G) a → ∃ p ∃ q pair p (pair (pair (value (co_calls G) a) (value (co_rets G) a)) q) ∈ D" (!! lin_needs_step p q))
				(by taut (co_linearizable G H D I) (co_done G a) ln)))))
