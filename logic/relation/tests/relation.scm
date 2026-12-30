(define-library (logic relation tests relation)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic relation linear) F) logic/relation/linear:)
		(prefix (only (logic relation size) F) logic/relation/size:)
		(prefix (only (logic relation tests tactic) F) logic/relation/tests/tactic:)
		(prefix (only (logic word order at_most) F) logic/word/order/at_most:))
	(export F)
	(begin
		(define F (unit "logic/relation/tests/relation"))
		(import-unit F logic/relation/linear:F)
		(import-unit F logic/relation/size:F)
		(import-unit F logic/relation/tests/tactic:F)
		(import-unit F logic/word/order/at_most:F)
		(theorem F pub two_steps ((R class) (a b c set)) #"related R a b ∧ related R b c → related (closure R) a c"
			(proof
				(f #"related R a b → related (closure R) a b" related_closure_base)
				(g #"related (closure R) a b ∧ related R b c → related (closure R) a c" related_closure_step)
				(by taut f g)))
		(theorem F pub no_cycle ((C R class) (a set)) #"strict_order C R → ¬ related (closure R) a a"
			(proof
				(f #"strict_order C R → acyclic R ∧ closure R = R" strict_order_acyclic)
				(g #"acyclic R → ¬ related (closure R) a a" acyclic_at)
				(by taut f g)))
		(theorem F pub pair_finite ((a b set)) #"finite (adjoin_class (adjoin_class empty_class a) b)"
			'(ax_mp (ax_mp finite_empty finite_adjoin) finite_adjoin))
		(theorem F pub one_sized ((a set) (bound n m set)) #"zEmpty n ∧ zSucc n m → has_size (adjoin_class empty_class a) m"
			(proof
				(f #"zEmpty n → has_size empty_class n" has_size_empty)
				(g #"(has_size empty_class n ∧ zSucc n m) ∧ ¬ a ∈ empty_class → has_size (adjoin_class empty_class a) m" has_size_adjoin)
				(h #"¬ a ∈ empty_class" in_empty)
				(by taut f g h)))
		(theorem F pub extension_prefixes ((C R class) (bound t a set))
			#"finite C ∧ strict_order C R → ∃ t (((strict_order C t ∧ total_on C t) ∧ R ⊆ t) ∧ ∀ a down_closed C R (before t a))"
			(proof
				(le #"finite C ∧ strict_order C R → ∃ w ((strict_order C w ∧ total_on C w) ∧ R ⊆ w)" (!! linear_extension w))
				(de #"strict_order C w ∧ R ⊆ w → down_closed C R (before w a)" down_closed_extension)
				(k1 #"(finite C ∧ strict_order C R) ∧ ((strict_order C w ∧ total_on C w) ∧ R ⊆ w) → down_closed C R (before w a)" (by taut de))
				(k2 #"(finite C ∧ strict_order C R) ∧ ((strict_order C w ∧ total_on C w) ∧ R ⊆ w) → ∀ a down_closed C R (before w a)" (!! iald a k1))
				(k3 #"(finite C ∧ strict_order C R) ∧ ((strict_order C w ∧ total_on C w) ∧ R ⊆ w) → ((strict_order C w ∧ total_on C w) ∧ R ⊆ w) ∧ ∀ a down_closed C R (before w a)"
					(iand anr k2))
				(k4 #"(finite C ∧ strict_order C R) ∧ ((strict_order C w ∧ total_on C w) ∧ R ⊆ w) → ∃ t (((strict_order C t ∧ total_on C t) ∧ R ⊆ t) ∧ ∀ a down_closed C R (before t a))"
					(by exi k3 w))
				(!! opsUse w le k4)))))
