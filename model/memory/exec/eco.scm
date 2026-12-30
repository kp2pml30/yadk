(define-library (model memory exec eco)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory exec derived) F) model/memory/exec/derived:))
	(export F)
	(begin
		(define F (unit "model/memory/exec/eco"))
		(import-unit F model/memory/exec/derived:F)
		(theorem F eco_mo_at ((G class) (a b set)) #"ex_wf G → related (ex_mo G) a b → a ∈ ex_W G ∧ b ∈ ex_W G"
			(proof
				(o #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(t #"relation_on (ex_W G) (ex_mo G) → related (ex_mo G) a b → a ∈ ex_W G ∧ b ∈ ex_W G" relation_on_at)
				(by taut o t (strict_order (ex_W G) (ex_mo G)))))
		(theorem F eco_mo_trans ((G class) (a b c set)) #"ex_wf G → related (ex_mo G) a b → related (ex_mo G) b c → related (ex_mo G) a c"
			(proof
				(o #"ex_wf G → strict_order (ex_W G) (ex_mo G)" ex_mo_order)
				(t #"transitive (ex_mo G) → related (ex_mo G) a b ∧ related (ex_mo G) b c → related (ex_mo G) a c" transitive_at)
				(by taut o t (strict_order (ex_W G) (ex_mo G)))))
		(theorem F eco_fr_mo ((G class) (a b c set)) #"ex_wf G → related (ex_fr G) a b → related (ex_mo G) b c → related (ex_fr G) a c"
			(proof
				(u #"related (ex_fr G) a b ↔ ∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z b)" (!! related_ex_fr z))
				(v #"related (ex_fr G) a c ↔ ∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z c)" (!! related_ex_fr z))
				(t #"ex_wf G → related (ex_mo G) z b → related (ex_mo G) b c → related (ex_mo G) z c" eco_mo_trans)
				(k #"ex_wf G ∧ related (ex_mo G) b c → related (ex_rf G) z a ∧ related (ex_mo G) z b → related (ex_rf G) z a ∧ related (ex_mo G) z c" (by taut t))
				(e #"ex_wf G ∧ related (ex_mo G) b c → ∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z b) → ∃ z (related (ex_rf G) z a ∧ related (ex_mo G) z c)" (!! eximd z k))
				(by taut u v e)))
		# `rf` and then `fr` is `mo`
		(theorem F eco_rf_fr ((G class) (a b c set)) #"ex_wf G → related (ex_rf G) a b → related (ex_fr G) b c → related (ex_mo G) a c"
			(proof
				(u #"related (ex_fr G) b c ↔ ∃ z (related (ex_rf G) z b ∧ related (ex_mo G) z c)" (!! related_ex_fr z))
				(q #"ex_wf G → related (ex_rf G) z b ∧ related (ex_rf G) a b → z = a" ex_rf_unique)
				(c1 #"z = a → (related (ex_mo G) z c ↔ related (ex_mo G) a c)" (by congr))
				(k #"ex_wf G ∧ related (ex_rf G) a b → (related (ex_rf G) z b ∧ related (ex_mo G) z c → related (ex_mo G) a c)" (by taut q c1))
				(e #"ex_wf G ∧ related (ex_rf G) a b → (∃ z (related (ex_rf G) z b ∧ related (ex_mo G) z c) → related (ex_mo G) a c)" (!! opsElim z k))
				(by taut u e)))
		# What `eco` from `a` is at: a read of `a`, a write by `mo` or `fr`, or a read of such a write
		(def F eco_at ((G class) (a y set) (dummy w set)) wff
			#"related (ex_rf G) a y ∨ (related (ex_mo G) a y ∨ related (ex_fr G) a y) ∨ ∃ w ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w y)")
		(theorem F eco_step ((G class) (a y z set)) #"ex_wf G → eco_at G a y → related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z → eco_at G a z"
			(proof
				(u #"eco_at G a y ↔ related (ex_rf G) a y ∨ (related (ex_mo G) a y ∨ related (ex_fr G) a y) ∨ ∃ w ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w y)" Lbiid)
				(v #"eco_at G a z ↔ related (ex_rf G) a z ∨ (related (ex_mo G) a z ∨ related (ex_fr G) a z) ∨ ∃ w ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w z)" Lbiid)
				(s1 #"related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z ↔ related (union_class (ex_rf G) (ex_mo G)) y z ∨ related (ex_fr G) y z" related_union)
				(s2 #"related (union_class (ex_rf G) (ex_mo G)) y z ↔ related (ex_rf G) y z ∨ related (ex_mo G) y z" related_union)
				(ry #"ex_wf G → related (ex_rf G) a y → (a ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G a = ex_loc G y ∧ ex_val G a = ex_val G y)" ex_rf_at)
				(rz #"ex_wf G → related (ex_rf G) y z → (y ∈ ex_W G ∧ z ∈ ex_R G) ∧ (ex_loc G y = ex_loc G z ∧ ex_val G y = ex_val G z)" ex_rf_at)
				(rw #"ex_wf G → related (ex_rf G) w y → (w ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G w = ex_loc G y ∧ ex_val G w = ex_val G y)" ex_rf_at)
				(my #"ex_wf G → related (ex_mo G) a y → a ∈ ex_W G ∧ y ∈ ex_W G" eco_mo_at)
				(mz #"ex_wf G → related (ex_mo G) y z → y ∈ ex_W G ∧ z ∈ ex_W G" eco_mo_at)
				(fy #"ex_wf G → related (ex_fr G) a y → (a ∈ ex_R G ∧ y ∈ ex_W G) ∧ ex_loc G a = ex_loc G y" ex_fr_at)
				(fz #"ex_wf G → related (ex_fr G) y z → (y ∈ ex_R G ∧ z ∈ ex_W G) ∧ ex_loc G y = ex_loc G z" ex_fr_at)
				(n #"y ∈ ex_R G → ¬ y ∈ ex_W G" ex_R_not_W)
				(mm #"ex_wf G → related (ex_mo G) a y → related (ex_mo G) y z → related (ex_mo G) a z" eco_mo_trans)
				(fm #"ex_wf G → related (ex_fr G) a y → related (ex_mo G) y z → related (ex_fr G) a z" eco_fr_mo)
				(rf #"ex_wf G → related (ex_rf G) a y → related (ex_fr G) y z → related (ex_mo G) a z" eco_rf_fr)
				(rfw #"ex_wf G → related (ex_rf G) w y → related (ex_fr G) y z → related (ex_mo G) w z" eco_rf_fr)
				(mw #"ex_wf G → related (ex_mo G) a w → related (ex_mo G) w z → related (ex_mo G) a z" eco_mo_trans)
				(fw #"ex_wf G → related (ex_fr G) a w → related (ex_mo G) w z → related (ex_fr G) a z" eco_fr_mo)
				(i #"(related (ex_mo G) a y ∨ related (ex_fr G) a y) ∧ related (ex_rf G) y z → (related (ex_mo G) a y ∨ related (ex_fr G) a y) ∧ related (ex_rf G) y z" Lid)
				(e #"(related (ex_mo G) a y ∨ related (ex_fr G) a y) ∧ related (ex_rf G) y z → ∃ w ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w z)" (by exi i y))
				(k #"ex_wf G ∧ related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z → ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w y → related (ex_mo G) a z ∨ related (ex_fr G) a z)"
					(by taut s1 s2 rw rz mz n rfw mw fw))
				(l #"ex_wf G ∧ related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z → (∃ w ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w y) → related (ex_mo G) a z ∨ related (ex_fr G) a z)" (!! opsElim w k))
				(c1 #"ex_wf G → related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z → related (ex_rf G) a y → related (ex_mo G) a z" (by taut s1 s2 ry rz mz n rf))
				(c2 #"ex_wf G → related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z → related (ex_mo G) a y ∨ related (ex_fr G) a y → related (ex_rf G) y z ∨ related (ex_mo G) a z ∨ related (ex_fr G) a z"
					(by taut s1 s2 my fy fz n mm fm))
				(by taut u v c1 c2 e l)))
		(theorem F pub ex_eco_into_write ((G class) (a b set)) #"ex_wf G → b ∈ ex_W G → related (ex_eco G) a b → related (ex_mo G) a b ∨ related (ex_fr G) a b"
			(proof
				(m #"y ∈ {x | eco_at G a x} ↔ eco_at G a y" (!! in_abs x (by subst)))
				(n #"z ∈ {x | eco_at G a x} ↔ eco_at G a z" (!! in_abs x (by subst)))
				(mb #"b ∈ {x | eco_at G a x} ↔ eco_at G a b" (!! in_abs x (by subst)))
				(v #"eco_at G a z ↔ related (ex_rf G) a z ∨ (related (ex_mo G) a z ∨ related (ex_fr G) a z) ∨ ∃ w ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w z)" Lbiid)
				(s1 #"related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a z ↔ related (union_class (ex_rf G) (ex_mo G)) a z ∨ related (ex_fr G) a z" related_union)
				(s2 #"related (union_class (ex_rf G) (ex_mo G)) a z ↔ related (ex_rf G) a z ∨ related (ex_mo G) a z" related_union)
				(t #"ex_wf G → eco_at G a y → related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z → eco_at G a z" eco_step)
				(k1 #"ex_wf G → (related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a z → z ∈ {x | eco_at G a x})" (by taut n v s1 s2))
				(k2 #"ex_wf G → (y ∈ {x | eco_at G a x} ∧ related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z → z ∈ {x | eco_at G a x})" (by taut m n t))
				(g1 #"ex_wf G → ∀ z (related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a z → z ∈ {x | eco_at G a x})" (!! iald z k1))
				(g2 #"ex_wf G → ∀ y ∀ z (y ∈ {x | eco_at G a x} ∧ related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z → z ∈ {x | eco_at G a x})" (!! iald y (!! iald z k2)))
				(ci #"∀ z (related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) a z → z ∈ {x | eco_at G a x}) → ∀ y ∀ z (y ∈ {x | eco_at G a x} ∧ related (union_class (union_class (ex_rf G) (ex_mo G)) (ex_fr G)) y z → z ∈ {x | eco_at G a x}) → related (ex_eco G) a b → b ∈ {x | eco_at G a x}"
					(!! closure_induction y z))
				(ub #"eco_at G a b ↔ related (ex_rf G) a b ∨ (related (ex_mo G) a b ∨ related (ex_fr G) a b) ∨ ∃ w ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w b)" Lbiid)
				(nb #"b ∈ ex_R G → ¬ b ∈ ex_W G" ex_R_not_W)
				(ra #"ex_wf G → related (ex_rf G) a b → (a ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" ex_rf_at)
				(rw #"ex_wf G → related (ex_rf G) w b → (w ∈ ex_W G ∧ b ∈ ex_R G) ∧ (ex_loc G w = ex_loc G b ∧ ex_val G w = ex_val G b)" ex_rf_at)
				(k #"ex_wf G → ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w b → b ∈ ex_R G)" (by taut rw))
				(e #"ex_wf G → (∃ w ((related (ex_mo G) a w ∨ related (ex_fr G) a w) ∧ related (ex_rf G) w b) → b ∈ ex_R G)" (!! opsElim w k))
				(by taut g1 g2 ci mb ub nb ra e)))))
