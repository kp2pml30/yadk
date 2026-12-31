(define-library (backend baseline proof raw-elf-forgetedge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-forgetedge"))
		(import-unit F model/yair/raw/bodies:F)
		(def F rbe_forgetArgs ((M G A B P K class)) wff
			#"(yb_at G A (yb_bv u40) P ∧ yb_at G B (yb_bv u40) K) ∧ (¬ paLT word_mod64 (pAdd P K) ∧ ym_mapped M P K)")

		# The do case keeps both endpoints of the step
		(theorem F rbe_doAt ((W L M class) (s u g d c e t n i o j set))
			#"s = ym_state g d c e t n i ∧ i = yb_do o j → (related (ym_step W L M) s u ↔ yi_dos M g d c e t n o j u)"
			(proof
				(from #"s = ym_state g d c e t n i ∧ related (ym_step W L M) s u → yi_step_case W L M g d c e t n i u" yi_case_of)
				(eq #"i = yb_do o j → (yi_step_case W L M g d c e t n i u ↔ yi_step_case W L M g d c e t n (yb_do o j) u)" (by congr))
				(op #"yi_step_case W L M g d c e t n (yb_do o j) u → yi_dos M g d c e t n o j u" yi_dos_of)
				(a #"i = yb_do o j ∧ yi_dos M g d c e t n o j u → i = yb_do o j ∧ yi_dos M g d c e t n o j u" Lid)
				(b #"i = yb_do o j ∧ yi_dos M g d c e t n o j u → ∃ o1 ∃ j1 (i = yb_do o1 j1 ∧ yi_dos M g d c e t n o1 j1 u)" (by exi a o j))
				(back #"i = yb_do o j ∧ yi_dos M g d c e t n o j u → yi_step_do M g d c e t n i u" b)
				(to #"s = ym_state g d c e t n i ∧ yi_step_case W L M g d c e t n i u → related (ym_step W L M) s u" yi_step_of)
				(by taut from eq op back to (yi_step_case W L M g d c e t n i u))))
		(theorem F rbe_doEdge ((W L M O class) (s u g d c e t n i j set) (ho #"is_set O"))
			#"s = ym_state g d c e t n i ∧ i = yb_do O j → (related (ym_step W L M) s u ↔ yi_dos M g d c e t n O j u)"
			(proof
				(at #"s = ym_state g d c e t n i ∧ i = yb_do o j → (related (ym_step W L M) s u ↔ yi_dos M g d c e t n o j u)" rbe_doAt)
				(body #"o = O → (i = yb_do o j ↔ i = yb_do O j)" (by congr))
				(op #"o = O → (yi_dos M g d c e t n o j u ↔ yi_dos M g d c e t n O j u)" (by congr))
				(go #"o = O → s = ym_state g d c e t n i ∧ i = yb_do O j → (related (ym_step W L M) s u ↔ yi_dos M g d c e t n O j u)" (by taut at body op))
				(ax_mp ho (!! yi_val0 o go))))

		(theorem F rbe_forgetUse ((M class) (u g d c e t n a b j set) (bound p k set) (Q wff)
				(h #"(yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) → Q"))
			#"ym_forget_step M g d c e t n (ym_forget a b) j u → Q"
			(proof (by cases (open ym_forget_step) h)))
		(theorem F rbe_forgetPack ((M class) (g a b p1 k1 set) (bound p k set))
			#"(yb_at g a (yb_bv u40) p1 ∧ yb_at g b (yb_bv u40) k1) ∧ (¬ paLT word_mod64 (pAdd p1 k1) ∧ ym_mapped M p1 k1) → ∃ p ∃ k rbe_forgetArgs M g a b p k"
			(proof (by builds (open rbe_forgetArgs))))
		(theorem F pub rbe_invertForget ((W L M class) (s u g d c e t n i a b j set) (bound p k set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_do (ym_forget a b) j → ∃ p ∃ k rbe_forgetArgs M g a b p k"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_do (ym_forget a b) j → (related (ym_step W L M) s u ↔ yi_dos M g d c e t n (ym_forget a b) j u)" (rbe_doEdge ym_pair_set))
				(args #"yi_dos M g d c e t n (ym_forget a b) j u → ∃ p ∃ k rbe_forgetArgs M g a b p k" (Lsyl (!! rbe_forgetUse p1 k1 (!! rbe_forgetPack p k)) yi_forget_only))
				(by taut edge args)))

		(theorem F pub rbe_liftForget ((W L M class) (s u g d c e t n i a b j set))
			#"(s = ym_state g d c e t n i ∧ i = yb_do (ym_forget a b) j) ∧ ym_forget_step M g d c e t n (ym_forget a b) j u → related (ym_step W L M) s u"
			'(mpbird (Lsyl (rbe_doEdge ym_pair_set) anl) (orrd anr)))
	))
