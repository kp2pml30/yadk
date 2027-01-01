(define-library (backend baseline proof raw-elf-wrong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw names) F) model/yair/raw/names:)
		(prefix (only (logic bytes sets) F) logic/bytes/sets:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-wrong"))
		(import-unit F model/yair/raw/names:F)
		(import-unit F logic/bytes/sets:F)
		(def F rbe_falseFx ((W L F G D V H class) (dummy i a set)) wff
			#"ym_false W L F G V ∧ H = {i | ∃ a ((ym_int_name F a ∨ ym_ptr_name F a) ∧ pair a i ∈ D)}")

		# A new pair lies in the double power bound of the new name and its loads
		(theorem F rbe_newDepBound ((a i x h o p q set) (bound z set))
			#"(o = adjoin_class h x ∧ iPowerBound o p ∧ iPowerBound p q) ∧ (a = x ∧ i ∈ h) → (z = pair a i → z ∈ q)"
			(proof
				(mem #"i ∈ o ↔ i ∈_set o" (bitr set_mem mMember))
				(name #"a ∈ o ↔ a ∈_set o" (bitr set_mem mMember))
				(out #"z ∈ q ↔ z ∈_set q" (bitr set_mem mMember))
				(aa #"a ∈ adjoin_class h x ↔ a ∈ h ∨ a = x" in_adjoin)
				(ii #"i ∈ adjoin_class h x ↔ i ∈ h ∨ i = x" in_adjoin)
				(ca #"o = adjoin_class h x → (a ∈ o ↔ a ∈ adjoin_class h x)" (by congr))
				(ci #"o = adjoin_class h x → (i ∈ o ↔ i ∈ adjoin_class h x)" (by congr))
				(op #"zOp a i z ↔ z = pair a i" pair_op)
				(bound #"((iPowerBound o p ∧ iPowerBound p q) ∧ (a ∈_set o ∧ i ∈_set o)) → (zOp a i z → z ∈_set q)" (!! bsOp z anll anlr anrl anrr))
				(by taut mem name out aa ii ca ci op bound)))
		(theorem F rbe_depsBound ((d h x o p q set) (bound z set))
			#"o = adjoin_class h x ∧ iPowerBound o p ∧ iPowerBound p q → (z ∈ ym_deps_set d x h → z ∈ union_class d q)"
			(proof
				(r0 #"yi_pairs (relationClass a i ((a = x ∧ i ∈ h) ∨ (¬ a = x ∧ pair a i ∈ d)))" (!! yi_rel_pairs a i))
				(r1 #"yi_pairs (ym_deps_set d x h)" r0)
				(r2 #"z ∈ ym_deps_set d x h → ∃ a ∃ i z = pair a i" (ax_mp r1 (!! yi_pairs_at a i)))
				(eq #"b = a ∧ j = i → (((b = x ∧ j ∈ h) ∨ (¬ b = x ∧ pair b j ∈ d)) ↔ ((a = x ∧ i ∈ h) ∨ (¬ a = x ∧ pair a i ∈ d)))" (by congr))
				(atx #"pair a i ∈ ym_deps_set d x h ↔ (a = x ∧ i ∈ h) ∨ (¬ a = x ∧ pair a i ∈ d)" (!! ym_rel_class b j eq))
				(c1 #"z = pair a i → (z ∈ ym_deps_set d x h ↔ pair a i ∈ ym_deps_set d x h)" (by congr))
				(c2 #"z = pair a i → (z ∈ d ↔ pair a i ∈ d)" (by congr))
				(u0 #"z ∈ union_class d q ↔ z ∈ d ∨ z ∈ q" in_union)
				(new #"(o = adjoin_class h x ∧ iPowerBound o p ∧ iPowerBound p q) ∧ (a = x ∧ i ∈ h) → (z = pair a i → z ∈ q)" (!! rbe_newDepBound z))
				(k #"z = pair a i → o = adjoin_class h x ∧ iPowerBound o p ∧ iPowerBound p q → (z ∈ ym_deps_set d x h → z ∈ union_class d q)" (by taut atx c1 c2 u0 new))
				(k1 #"(∃ a ∃ i z = pair a i) → o = adjoin_class h x ∧ iPowerBound o p ∧ iPowerBound p q → (z ∈ ym_deps_set d x h → z ∈ union_class d q)" (!! eex a (!! eex i k)))
				(by taut r2 k1)))
		(theorem F rbe_depsSet ((d x h set)) #"is_set (ym_deps_set d x h)"
			(proof
				(sub #"o = adjoin_class h x ∧ iPowerBound o p ∧ iPowerBound p q → ym_deps_set d x h ⊆ union_class d q" (!! iald z (!! rbe_depsBound z)))
				(box #"ym_deps_set d x h ⊆ union_class d q → is_set (ym_deps_set d x h)" (ax_mp ym_union_sets sub_is_set))
				(step #"o = adjoin_class h x → iPowerBound o p → iPowerBound p q → is_set (ym_deps_set d x h)" (by taut sub box))
				(a0 #"o = adjoin_class h x → iPowerBound o p → is_set (ym_deps_set d x h)" (exp (Lmpd (La1i (!! powerBound q)) (!! opsElim q (imp step)))))
				(a1 #"o = adjoin_class h x → is_set (ym_deps_set d x h)" (Lmpd (La1i (!! powerBound p)) (!! opsElim p a0)))
				(ax_mp (ax_mp set_is_set adjoin_is_set) (!! eex o a1))))
		(theorem F pub rbe_falseWrong ((W L F class) (g d c t n x j v h u set))
			#"rbe_falseFx W L F g d v h ∧ u = ym_state (yb_set g x v) (ym_deps_set d x h) c u1 t n j → ym_wrong u"
			(proof
				(eq #"a = yb_set g x v ∧ b = ym_deps_set d x h → (u = ym_state a b c u1 t n j ↔ u = ym_state (yb_set g x v) (ym_deps_set d x h) c u1 t n j)" (by congr))
				(wr #"u = ym_state a b c u1 t n j → ym_wrong u" (by builds (open ym_wrong)))
				(!! opsUse a (La1i (ax_mp set_is_set yn_set_set)) @ !! opsUse b (La1i rbe_depsSet)
					@ Lsyl wr @ mpbird (Lsyl eq (iand anlr anr)) (Lsyl anlr anl))))
	))
