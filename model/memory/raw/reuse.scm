(define-library (model memory raw reuse)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:))
	(export F)
	(begin
		(define F (unit "model/memory/raw/reuse"))
		(import-unit F model/memory/raw/raw:F)
		(def F raw_overlap ((O L M class)) wff #"¬ L = M ∧ (related O L M ∨ related O M L)")
		(def F raw_own ((G class) (a set)) wff #"a ∈ ex_access G ∧ ¬ a ∈ ex_init G")
		(def F raw_mixed_at ((G O class) (a b set)) wff
			#"(raw_own G a ∧ raw_own G b) ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ (¬ related (imm_hb G) a b ∧ ¬ related (imm_hb G) b a)")
		(def F raw_mixed ((G O class) (dummy x y set)) wff #"∃ x ∃ y raw_mixed_at G O x y")
		(def F raw_stale_at ((G O class) (a b set) (dummy v set)) wff
			#"((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G b ∧ b ∈ ex_R G)) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ related (imm_hb G) a b ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G b) ∧ (related (imm_hb G) a v ∧ related (imm_hb G) v b))")
		(def F raw_stale ((G O class) (dummy x y set)) wff #"∃ x ∃ y raw_stale_at G O x y")
		(def F raw_reuse ((G O class)) wff #"raw_consistent G ∧ (raw_mixed G O ∨ raw_stale G O)")
		(theorem F pub raw_mixed_of ((G O class) (a b set)) #"raw_mixed_at G O a b → raw_mixed G O"
			(proof (h #"raw_mixed_at G O a b → raw_mixed_at G O a b" Lid) (by exi h a b)))
		(theorem F pub raw_stale_of ((G O class) (a b set)) #"raw_stale_at G O a b → raw_stale G O"
			(proof (h #"raw_stale_at G O a b → raw_stale_at G O a b" Lid) (by exi h a b)))
		(theorem F pub raw_reuse_consistent ((G O class)) #"raw_reuse G O → raw_consistent G"
			(proof (u #"raw_reuse G O ↔ raw_consistent G ∧ (raw_mixed G O ∨ raw_stale G O)" Lbiid) (by taut u)))
		(theorem F pub raw_fresh_between ((G O class) (a b set) (bound v set))
			#"¬ raw_stale G O → ((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G b ∧ b ∈ ex_R G)) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ related (imm_hb G) a b → ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G b) ∧ (related (imm_hb G) a v ∧ related (imm_hb G) v b))"
			(proof
				(s #"raw_stale_at G O a b → raw_stale G O" raw_stale_of)
				(u #"raw_stale_at G O a b ↔ ((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G b ∧ b ∈ ex_R G)) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ related (imm_hb G) a b ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G b) ∧ (related (imm_hb G) a v ∧ related (imm_hb G) v b))" Lbiid)
				(by taut s u)))
		(theorem F pub raw_mixed_ordered ((G O class) (a b set))
			#"¬ raw_mixed G O → (raw_own G a ∧ raw_own G b) ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) → related (imm_hb G) a b ∨ related (imm_hb G) b a"
			(proof
				(s #"raw_mixed_at G O a b → raw_mixed G O" raw_mixed_of)
				(u #"raw_mixed_at G O a b ↔ (raw_own G a ∧ raw_own G b) ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ (¬ related (imm_hb G) a b ∧ ¬ related (imm_hb G) b a)" Lbiid)
				(by taut s u)))
		(theorem F pub raw_apart_no_reuse ((G O class) (bound x y set))
			#"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → ¬ raw_reuse G O"
			(proof
				(h #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → ∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y))" Lid)
				(i #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → (raw_own G a ∧ raw_own G b → ¬ raw_overlap O (ex_loc G a) (ex_loc G b))" (by inst h a b))
				(um #"raw_mixed_at G O a b ↔ (raw_own G a ∧ raw_own G b) ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ (¬ related (imm_hb G) a b ∧ ¬ related (imm_hb G) b a)" Lbiid)
				(us #"raw_stale_at G O a b ↔ ((raw_own G a ∧ a ∈ ex_W G) ∧ (raw_own G b ∧ b ∈ ex_R G)) ∧ raw_overlap O (ex_loc G a) (ex_loc G b) ∧ related (imm_hb G) a b ∧ ¬ ∃ v ((v ∈ ex_W G ∧ ex_loc G v = ex_loc G b) ∧ (related (imm_hb G) a v ∧ related (imm_hb G) v b))" Lbiid)
				(k1 #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → raw_mixed_at G O a b → ¬ T." (by taut i um))
				(k2 #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → raw_stale_at G O a b → ¬ T." (by taut i us))
				(e1 #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → ∃ a ∃ b raw_mixed_at G O a b → ¬ T." (!! opsElim a (!! opsElim b k1)))
				(e2 #"∀ x ∀ y (raw_own G x ∧ raw_own G y → ¬ raw_overlap O (ex_loc G x) (ex_loc G y)) → ∃ a ∃ b raw_stale_at G O a b → ¬ T." (!! opsElim a (!! opsElim b k2)))
				(dm #"raw_mixed G O ↔ ∃ a ∃ b raw_mixed_at G O a b" Lbiid)
				(ds #"raw_stale G O ↔ ∃ a ∃ b raw_stale_at G O a b" Lbiid)
				(by taut e1 e2 dm ds (raw_reuse G O))))))
