(define-library (model memory raw raw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw imm) F) model/memory/raw/imm:))
	(export F)
	(begin
		(define F (unit "model/memory/raw/raw"))
		(import-unit F model/memory/raw/imm:F)
		(def F raw_barrier ((G class)) class #"union_class (imm_Wrel G) (imm_Frel G)")
		(def F raw_publication ((G class)) wff
			#"irreflexive (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))))")
		(def F raw_consistent ((G class)) wff #"imm_consistent G ∧ raw_publication G")
		(def F raw_ub ((G class)) wff #"raw_consistent G ∧ racy G (imm_hb G)")
		(theorem F pub in_raw_barrier ((G class) (a set)) #"a ∈ raw_barrier G ↔ a ∈ imm_Wrel G ∨ a ∈ imm_Frel G" 'in_union)
		(theorem F pub raw_publication_at ((G class) (a b c set))
			#"raw_publication G → a ∈ ex_W G ∧ (related (ex_po G) a b ∧ b ∈ raw_barrier G) → reaches (union_class (imm_ar G) (imm_addr G)) b c → ¬ related (ex_eco G) c a"
			(proof
				(ir #"raw_publication G → ¬ related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) a a" irreflexive_at)
				(p1 #"related (compose (identity_on (ex_W G)) (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))))) a a ↔ a ∈ ex_W G ∧ related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))) a a" related_identity_compose)
				(c2 #"related (compose (ex_po G) (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)))) a a ↔ ∃ z (related (ex_po G) a z ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) z a)" (!! related_compose z))
				(h2 #"related (ex_po G) a b ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) b a → related (ex_po G) a b ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) b a" Lid)
				(e2 #"related (ex_po G) a b ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) b a → ∃ z (related (ex_po G) a z ∧ related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) z a)" (by exi h2 b))
				(p3 #"related (compose (identity_on (raw_barrier G)) (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G))) b a ↔ b ∈ raw_barrier G ∧ related (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)) b a" related_identity_compose)
				(c4 #"related (compose (star (union_class (imm_ar G) (imm_addr G))) (ex_eco G)) b a ↔ ∃ z (related (star (union_class (imm_ar G) (imm_addr G))) b z ∧ related (ex_eco G) z a)" (!! related_compose z))
				(h4 #"related (star (union_class (imm_ar G) (imm_addr G))) b c ∧ related (ex_eco G) c a → related (star (union_class (imm_ar G) (imm_addr G))) b c ∧ related (ex_eco G) c a" Lid)
				(e4 #"related (star (union_class (imm_ar G) (imm_addr G))) b c ∧ related (ex_eco G) c a → ∃ z (related (star (union_class (imm_ar G) (imm_addr G))) b z ∧ related (ex_eco G) z a)" (by exi h4 c))
				(s #"related (star (union_class (imm_ar G) (imm_addr G))) b c ↔ reaches (union_class (imm_ar G) (imm_addr G)) b c" related_star)
				(by taut ir p1 c2 e2 p3 c4 e4 s)))
		(theorem F pub raw_consistent_imm ((G class)) #"raw_consistent G → imm_consistent G"
			(proof (u #"raw_consistent G ↔ imm_consistent G ∧ raw_publication G" Lbiid) (by taut u)))
		(theorem F pub raw_consistent_publication ((G class)) #"raw_consistent G → raw_publication G"
			(proof (u #"raw_consistent G ↔ imm_consistent G ∧ raw_publication G" Lbiid) (by taut u)))
		(theorem F pub raw_ub_consistent ((G class)) #"raw_ub G → raw_consistent G"
			(proof (u #"raw_ub G ↔ raw_consistent G ∧ racy G (imm_hb G)" Lbiid) (by taut u)))
		(theorem F pub raw_ub_of_race ((G class) (a b set)) #"raw_consistent G ∧ ex_race G (imm_hb G) a b → raw_ub G"
			(proof
				(u #"raw_ub G ↔ raw_consistent G ∧ racy G (imm_hb G)" Lbiid)
				(r #"ex_race G (imm_hb G) a b → racy G (imm_hb G)" racy_of_race)
				(by taut u r)))
		(theorem F raw_publication_empty () #"raw_publication empty_class"
			(proof
				(p #"related (compose (identity_on (ex_W empty_class)) (compose (ex_po empty_class) (compose (identity_on (raw_barrier empty_class)) (compose (star (union_class (imm_ar empty_class) (imm_addr empty_class))) (ex_eco empty_class))))) x x ↔ x ∈ ex_W empty_class ∧ related (compose (ex_po empty_class) (compose (identity_on (raw_barrier empty_class)) (compose (star (union_class (imm_ar empty_class) (imm_addr empty_class))) (ex_eco empty_class)))) x x" related_identity_compose)
				(nw #"¬ x ∈ ex_W empty_class" write_none)
				(n #"¬ related (compose (identity_on (ex_W empty_class)) (compose (ex_po empty_class) (compose (identity_on (raw_barrier empty_class)) (compose (star (union_class (imm_ar empty_class) (imm_addr empty_class))) (ex_eco empty_class))))) x x" (by taut p nw))
				(!! ax_gen x n)))
		(theorem F pub raw_consistent_empty () #"raw_consistent empty_class"
			(proof
				(u #"raw_consistent empty_class ↔ imm_consistent empty_class ∧ raw_publication empty_class" Lbiid)
				(i #"imm_consistent empty_class" imm_consistent_empty)
				(p #"raw_publication empty_class" raw_publication_empty)
				(by taut u i p)))
		(theorem F pub raw_no_ub_empty () #"¬ raw_ub empty_class"
			(proof
				(u #"raw_ub empty_class ↔ raw_consistent empty_class ∧ racy empty_class (imm_hb empty_class)" Lbiid)
				(r #"ex_race empty_class (imm_hb empty_class) x y ↔ (x ∈ ex_access empty_class ∧ y ∈ ex_access empty_class) ∧ ¬ x = y ∧ ex_loc empty_class x = ex_loc empty_class y ∧ (x ∈ ex_W empty_class ∨ y ∈ ex_W empty_class) ∧ (ex_ord empty_class x = ord_na ∨ ex_ord empty_class y = ord_na) ∧ ¬ related (imm_hb empty_class) x y ∧ ¬ related (imm_hb empty_class) y x" Lbiid)
				(m #"x ∈ ex_access empty_class ↔ x ∈ ex_R empty_class ∨ x ∈ ex_W empty_class" in_ex_access)
				(nr #"¬ x ∈ ex_R empty_class" read_none)
				(nw #"¬ x ∈ ex_W empty_class" write_none)
				(k1 #"ex_race empty_class (imm_hb empty_class) x y → ¬ racy empty_class (imm_hb empty_class)" (by taut r m nr nw))
				(k2 #"∃ x ∃ y ex_race empty_class (imm_hb empty_class) x y → ¬ racy empty_class (imm_hb empty_class)" (!! eex x (!! eex y k1)))
				(d #"racy empty_class (imm_hb empty_class) ↔ ∃ x ∃ y ex_race empty_class (imm_hb empty_class) x y" Lbiid)
				(by taut u k2 d)))))
