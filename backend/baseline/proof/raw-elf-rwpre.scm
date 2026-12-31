(define-library (backend baseline proof raw-elf-rwpre)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-rwpre"))
		(import-unit F model/yair/raw/bodies:F)
		(def F rbe_rwArgs ((M G D F A B V P K Q class)) wff
			#"(yb_at G F (yb_bv u40) V ∧ yb_at G A (yb_bv u40) P ∧ yb_at G B (yb_bv u40) K) ∧ (¬ paLT word_mod64 (pAdd P K) ∧ ym_mapped M P K) ∧ Q = union_class (ym_deps D F) (union_class (ym_deps D A) (ym_deps D B))")

		# The let case keeps both endpoints of the step
		(theorem F rbe_letAt ((W L M class) (s u g d c e t n i x o j set))
			#"s = ym_state g d c e t n i ∧ i = yb_let x o j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x o j u)"
			(proof
				(from #"s = ym_state g d c e t n i ∧ related (ym_step W L M) s u → yi_step_case W L M g d c e t n i u" yi_case_of)
				(eq #"i = yb_let x o j → (yi_step_case W L M g d c e t n i u ↔ yi_step_case W L M g d c e t n (yb_let x o j) u)" (by congr))
				(op #"yi_step_case W L M g d c e t n (yb_let x o j) u → yi_lets W L M g d c e t n x o j u" yi_lets_of)
				(a #"i = yb_let x o j ∧ yi_lets W L M g d c e t n x o j u → i = yb_let x o j ∧ yi_lets W L M g d c e t n x o j u" Lid)
				(b #"i = yb_let x o j ∧ yi_lets W L M g d c e t n x o j u → ∃ x1 ∃ o1 ∃ j1 (i = yb_let x1 o1 j1 ∧ yi_lets W L M g d c e t n x1 o1 j1 u)" (by exi a x o j))
				(back #"i = yb_let x o j ∧ yi_lets W L M g d c e t n x o j u → yi_step_let W L M g d c e t n i u" b)
				(to #"s = ym_state g d c e t n i ∧ yi_step_case W L M g d c e t n i u → related (ym_step W L M) s u" yi_step_of)
				(by taut from eq op back to (yi_step_case W L M g d c e t n i u))))
		(theorem F rbe_letEdge ((W L M O class) (s u g d c e t n i x j set) (ho #"is_set O"))
			#"s = ym_state g d c e t n i ∧ i = yb_let x O j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x O j u)"
			(proof
				(at #"s = ym_state g d c e t n i ∧ i = yb_let x o j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x o j u)" rbe_letAt)
				(body #"o = O → (i = yb_let x o j ↔ i = yb_let x O j)" (by congr))
				(op #"o = O → (yi_lets W L M g d c e t n x o j u ↔ yi_lets W L M g d c e t n x O j u)" (by congr))
				(go #"o = O → s = ym_state g d c e t n i ∧ i = yb_let x O j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x O j u)" (by taut at body op))
				(ax_mp ho (!! yi_val0 o go))))

		(theorem F rbe_readUse ((M class) (Q wff) (u g d c e t n x f a b j set) (bound v p k q set)
				(h #"(yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → Q"))
			#"ym_read_step M g d c e t n x (linux_amd64_read f a b) j u → Q"
			(proof
				(args #"(yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) → Q" (ax_mp yi_three_set (!! yi_val0 q (Lcom12 (exp h)))))
				(by cases (open ym_read_step) args)))
		(theorem F rbe_writeUse ((M class) (Q wff) (u g d c e t n x f a b j set) (bound v p k q set)
				(h #"(yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → Q"))
			#"ym_write_step M g d c e t n x (linux_amd64_write f a b) j u → Q"
			(proof (by cases (open ym_write_step) h)))
		(theorem F rbe_rwPack ((M class) (g d f a b v1 p1 k1 q1 set) (bound v p k q set))
			#"(yb_at g f (yb_bv u40) v1 ∧ yb_at g a (yb_bv u40) p1 ∧ yb_at g b (yb_bv u40) k1) ∧ (¬ paLT word_mod64 (pAdd p1 k1) ∧ ym_mapped M p1 k1) ∧ q1 = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → ∃ v ∃ p ∃ k ∃ q rbe_rwArgs M g d f a b v p k q"
			(proof (by builds (open rbe_rwArgs))))
		(theorem F pub rbe_invertRead ((W L M class) (s u g d c e t n i x f a b j set) (bound v p k q set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (linux_amd64_read f a b) j → ∃ v ∃ p ∃ k ∃ q rbe_rwArgs M g d f a b v p k q"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_read f a b) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (linux_amd64_read f a b) j u)" (rbe_letEdge ym_pair_set))
				(args #"yi_lets W L M g d c e t n x (linux_amd64_read f a b) j u → ∃ v ∃ p ∃ k ∃ q rbe_rwArgs M g d f a b v p k q" (yi_get_only (!! rbe_readUse v1 p1 k1 q1 (!! rbe_rwPack v p k q))))
				(by taut edge args)))
		(theorem F pub rbe_invertWrite ((W L M class) (s u g d c e t n i x f a b j set) (bound v p k q set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (linux_amd64_write f a b) j → ∃ v ∃ p ∃ k ∃ q rbe_rwArgs M g d f a b v p k q"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_write f a b) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (linux_amd64_write f a b) j u)" (rbe_letEdge ym_pair_set))
				(args #"yi_lets W L M g d c e t n x (linux_amd64_write f a b) j u → ∃ v ∃ p ∃ k ∃ q rbe_rwArgs M g d f a b v p k q" (yi_put_only (!! rbe_writeUse v1 p1 k1 q1 (!! rbe_rwPack v p k q))))
				(by taut edge args)))

		(theorem F pub rbe_liftRead ((W L M class) (s u g d c e t n i x f a b j set))
			#"(s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_read f a b) j) ∧ ym_read_step M g d c e t n x (linux_amd64_read f a b) j u → related (ym_step W L M) s u"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_read f a b) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (linux_amd64_read f a b) j u)" (rbe_letEdge ym_pair_set))
				(by taut edge (yi_lets W L M g d c e t n x (linux_amd64_read f a b) j u))))
		(theorem F pub rbe_liftWrite ((W L M class) (s u g d c e t n i x f a b j set))
			#"(s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_write f a b) j) ∧ ym_write_step M g d c e t n x (linux_amd64_write f a b) j u → related (ym_step W L M) s u"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_write f a b) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (linux_amd64_write f a b) j u)" (rbe_letEdge ym_pair_set))
				(by taut edge (yi_lets W L M g d c e t n x (linux_amd64_write f a b) j u))))
	))
