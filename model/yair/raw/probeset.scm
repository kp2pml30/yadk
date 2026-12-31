(define-library (model yair raw probeset)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw blocklead) F) model/yair/raw/blocklead:)
		(prefix (only (model yair raw targets) F) model/yair/raw/targets:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probeset"))
		(import-unit F model/yair/raw/blocklead:F)
		(import-unit F model/yair/raw/targets:F)
		# An update adds at most one pair to the old environment
		(theorem F yc_set_update ((G X V class)) #"is_set G → is_set (yb_set G X V)"
			(proof
				(r #"p ∈_class relationClass a b ((a = X ∧ b = V) ∨ (¬ a = X ∧ pr a b ∈ G)) ↔ ∃ a ∃ b (zOp a b p ∧ ((a = X ∧ b = V) ∨ (¬ a = X ∧ pr a b ∈ G)))" (!! relationBit a b))
				(m #"p ∈ yb_set G X V ↔ ∃ a ∃ b (zOp a b p ∧ ((a = X ∧ b = V) ∨ (¬ a = X ∧ pr a b ∈ G)))" (bitr set_mem r))
				(o #"zOp a b p → p = pr a b" (bi1i xOp))
				(e #"a = X → b = V → pr a b = pair X V" xPairEq)
				(t #"p = pr a b → pr a b = pair X V → p = pair X V" Teqtr)
				(c #"p = pr a b → (p ∈ G ↔ pr a b ∈ G)" (by congr))
				(i #"p ∈ adjoin_class G (pair X V) ↔ p ∈ G ∨ p = pair X V" in_adjoin)
				(h #"zOp a b p ∧ ((a = X ∧ b = V) ∨ (¬ a = X ∧ pr a b ∈ G)) → p ∈ adjoin_class G (pair X V)" (by taut o e t c i))
				(s #"yb_set G X V ⊆ adjoin_class G (pair X V)" (!! ax_gen p (Lsyl (!! eex a (!! eex b h)) (bi1i m))))
				(Lmpd (La1i s) (Lsyl sub_is_set ym_adjoin_set))))
		# The dependency map comes from the given target, even when written as a class
		(theorem F yc_target_deps ((G D C E S J K class) (u v n set) (hk #"is_set K"))
			#"yq_target u v n → u = ym_state G D C E S J K → is_set D"
			(proof
				(t #"u = ym_state G D C E S J K → u = ym_state g d c e v n k → ym_state G D C E S J K = ym_state g d c e v n k" Teqtr3)
				(p #"ym_state G D C E S J K = ym_state g d c e v n k → D = d" (anld (anld (anld (ym_state_sets hk)))))
				(s #"D = d → is_set D" (Lsyl (!! iex d) (opsSym Lid)))
				(h #"u = ym_state G D C E S J K → u = ym_state g d c e v n k → is_set D" (by taut t p s))
				(Lcom12 (!! yq_target_elim g d c e k h))))
		(theorem F yc_target_of ((G D class) (a c e z p l set))
			#"is_set G ∧ is_set D → a = ym_state G D c e z p l → yq_target a z p"
			(proof
				(t #"a = ym_state g d c e z p l → yq_target a z p" yq_target_of)
				(q #"g = G ∧ d = D → (a = ym_state g d c e z p l ↔ a = ym_state G D c e z p l)" (by congr))
				(h #"g = G ∧ d = D → a = ym_state G D c e z p l → yq_target a z p" (by taut t q))
				(!! yq_end_sets g d h)))
		(theorem F yc_seq_sets ((S J class)) #"seq_of S J seq_univ → is_set S ∧ is_set J"
			(proof
				(s #"seq_of S J seq_univ → ∃ z z = S" (!! seq_materialize z))
				(n #"pNat J → is_set J" (!! eximi p anr))
				(iand s (Lsyl n seq_nat))))
	))
