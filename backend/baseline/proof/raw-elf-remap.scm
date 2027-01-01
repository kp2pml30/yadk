(define-library (backend baseline proof raw-elf-remap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-window) F) backend/baseline/proof/raw-elf-window:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-remap"))
		(import-unit F backend/baseline/proof/raw-elf-window:F)

		(theorem F pub rbe_remapDomain ((M Z class)) #"rbe_Clean M → ym_domain (yq_remap M Z) = Z"
			'(Lsyl yq_remap_domain @ !! iald i @ !! iald b @ Lsyl yi_defined (anrd rbe_cleanMemory)))
		(theorem F rbe_remapUnion ((M Z P K class))
			#"rbe_Clean M ∧ Z = union_class (ym_domain M) (ym_window P K) → union_class (ym_domain M) (ym_window P K) ⊆ ym_domain (yq_remap M Z)"
			'(Lsyl sub_of_eq (opsSym (mEqTrd (Lsyl rbe_remapDomain anl) anr))))
		(theorem F pub rbe_remapGrow ((M Z P K class))
			#"rbe_Clean M ∧ Z = union_class (ym_domain M) (ym_window P K) → ym_domain M ⊆ ym_domain (yq_remap M Z)"
			'(Lsyl sub_trans (iand (La1i sub_union_left) rbe_remapUnion)))
		(theorem F pub rbe_remapWindow ((M Z P K class))
			#"rbe_Clean M ∧ Z = union_class (ym_domain M) (ym_window P K) → ym_window P K ⊆ ym_domain (yq_remap M Z)"
			'(Lsyl sub_trans (iand (La1i sub_union_right) rbe_remapUnion)))
		(theorem F rbe_windowMap ((M P K class))
			#"ym_window P K ⊆ ym_domain M ∧ pNat P → ym_mapped M P K"
			(proof
				(c #"a = pAdd P i → (value_defined M a ↔ value_defined M (pAdd P i))" (by congr))
				(w0 #"word_below K i ∧ pAdd P i = a → word_below K i ∧ pAdd P i = a" Lid)
				(w1 #"word_below K i ∧ pAdd P i = a → seq_win P K a" (by exi w0 i))
				(w #"word_below K i ∧ pAdd P i = a → a ∈ ym_window P K" (Lsyl (bi2i yq_window_at) w1))
				(!! iald i @ exp @ !! opsUseNat a (sylc pAddNat anlr (word_belowNat anr))
					@ mpbid (Lsyl c anrr) @ Lsyl (bi1i yq_domain_at) @ sylc sub_mem an3l (Lsyl w (iand anlr (opsSym anrr))))))
		(theorem F pub rbe_remapMapped ((M Z P K class))
			#"(rbe_Clean M ∧ Z = union_class (ym_domain M) (ym_window P K)) ∧ pNat P → ym_mapped (yq_remap M Z) P K"
			'(Lsyl rbe_windowMap (iand (Lsyl rbe_remapWindow anl) anr)))
		(theorem F rbe_remapEnv ((M Z class)) #"yi_env M → yi_env (yq_remap M Z)"
			(proof
				(v1 #"pr a v ∈ yq_remap M Z → bytes_at M a v ∨ (¬ value_defined M a ∧ v = mz)" (anrd (Lsyl (bi1i yi_remap_at) (bi2i xEdge))))
				(w1 #"pr a w ∈ yq_remap M Z → bytes_at M a w ∨ (¬ value_defined M a ∧ w = mz)" (anrd (Lsyl (bi1i yi_remap_at) (bi2i xEdge))))
				(d #"yi_env M → bytes_at M a v → value_defined M a" yi_defined)
				(e #"yi_env M → bytes_at M a w → value_defined M a" yi_defined)
				(o #"yi_env M → bytes_at M a v ∧ bytes_at M a w → v = w" (exp (sylc yi_env_at anl (iand (Lsyl (bi1i xEdge) anrl) (Lsyl (bi1i xEdge) anrr)))))
				(z #"v = mz ∧ w = mz → v = w" (mEqTrd anl (opsSym anr)))
				(h #"yi_env M → pr a v ∈ yq_remap M Z ∧ pr a w ∈ yq_remap M Z → v = w" (by taut v1 w1 d e o z))
				(!! yi_env_of a v w h)))
		(theorem F rbe_windowBound ((P K class) (a set))
			#"pNat P ∧ pNat K ∧ ¬ paLT u800000000000 (pAdd P K) → a ∈ ym_window P K → word_below word_mod64 a"
			(proof
				(n #"word_below K i → pNat i ∧ paLT i K" (iand (word_belowNat Lid) anr))
				(l #"(pNat P ∧ pNat K ∧ pNat i) ∧ (paLT i K ∧ ¬ paLT u800000000000 (pAdd P K)) → paLT (pAdd P i) word_mod64" (by lia :cert ((0 1) (1 1))))
				(s #"pNat P → pNat i → pNat (pAdd P i)" pAddNat)
				(c #"pAdd P i = a → ((pNat (pAdd P i) ∧ paLT (pAdd P i) word_mod64) ↔ (pNat a ∧ paLT a word_mod64))" (by congr))
				(w #"pNat a ∧ paLT a word_mod64 → word_below word_mod64 a" (iand (Lsyl yi_fin anl) anr))
				(h #"pNat P ∧ pNat K ∧ ¬ paLT u800000000000 (pAdd P K) → word_below K i ∧ pAdd P i = a → word_below word_mod64 a" (by taut n l s c w))
				(exp (sylc (!! opsElim i h) anl (Lsyl (bi1i yq_window_at) anr)))))
		(theorem F rbe_remapBound ((M Z P K class) (a v set))
			#"(rbe_Clean M ∧ Z = union_class (ym_domain M) (ym_window P K)) ∧ (pNat P ∧ pNat K ∧ ¬ paLT u800000000000 (pAdd P K)) → bytes_at (yq_remap M Z) a v → word_below word_mod64 a ∧ word_below word_mod8 v"
			(proof
				(e #"bytes_at (yq_remap M Z) a v ↔ a ∈ Z ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ v = mz))" yi_remap_at)
				(c #"Z = union_class (ym_domain M) (ym_window P K) → (a ∈ Z ↔ a ∈ union_class (ym_domain M) (ym_window P K))" (by congr))
				(u #"a ∈ union_class (ym_domain M) (ym_window P K) ↔ a ∈ ym_domain M ∨ a ∈ ym_window P K" in_union)
				(d #"a ∈ ym_domain M ↔ value_defined M a" yq_domain_at)
				(o #"rbe_Clean M → bytes_at M a v → word_below word_mod64 a ∧ word_below word_mod8 v" rbe_cleanAt)
				(w #"pNat P ∧ pNat K ∧ ¬ paLT u800000000000 (pAdd P K) → a ∈ ym_window P K → word_below word_mod64 a" rbe_windowBound)
				(z #"v = mz → pNat v ∧ paLT v word_mod8" (by lia :cert (#false ((0 1)))))
				(b #"v = mz → word_below word_mod8 v" (iand (Lsyl yi_fin (anld z)) (anrd z)))
				(by taut e c u d o w b)))
		(theorem F pub rbe_remapClean ((M Z P K class))
			#"(rbe_Clean M ∧ Z = union_class (ym_domain M) (ym_window P K)) ∧ (pNat P ∧ pNat K ∧ ¬ paLT u800000000000 (pAdd P K)) → rbe_Clean (yq_remap M Z)"
			'(iand (iand (La1i yi_remap_pairs) (Lsyl rbe_remapEnv (anrd (Lsyl rbe_cleanMemory anll)))) (!! iald a @ !! iald v rbe_remapBound)))
	))
