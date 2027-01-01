(define-library (backend baseline proof raw-elf-partialsafe)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-quiet) F) backend/baseline/proof/raw-elf-quiet:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-partialsafe"))
		(import-unit F backend/baseline/proof/raw-elf-quiet:F)

		(theorem F rbe_flagSafe ((W E Ls Z class) (l s g d c t n k m h u f a b set))
			#"(rbe_Basis W E l Ls Z ∧ rbe_Raw W l s g d c t n k m h) ∧ (related (ym_step W l m) s u ∧ u = ym_state f a c u1 t n b) → ¬ ym_wrong u"
			(proof
				(safe #"p = u1 ∧ e = mz → ((ym_wf W (adjoin_class empty_class (pair p e)) empty_class ∧ yb_layout W l ∧ ¬ ym_ub W (adjoin_class empty_class (pair p e)) empty_class) ↔ (ym_wf W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ yb_layout W l ∧ ¬ ym_ub W (adjoin_class empty_class (pair u1 mz)) empty_class))" (by congr))
				(at #"e = mz → (yq_at W l e empty_class s m h ↔ yq_at W l mz empty_class s m h)" (by congr))
				(next #"p = u1 → (u = ym_state f a c p t n b ↔ u = ym_state f a c u1 t n b)" (by congr))
				(!! opsUse p (La1i (xSetN tu1)) @ !! opsUse e (La1i ym_no_set) @ sylc (rbe_quietSafe empty_is_set)
					(mpbird (Lsyl safe (iand anlr anr)) (anwll (Lsyl rbe_basisSafe anll)))
					(iand (iand (mpbird (Lsyl at anr) (anwll (anld (Lsyl rbe_rawReached anlr)))) (anwll anrl))
						(iand (mpbird (Lsyl rbe_setFlag anr) (anwll (anld (Lsyl rbe_rawState anlr)))) (mpbird (Lsyl next anlr) (anwll anrr)))))))
		(theorem F pub rbe_partialSafe ((W E Ls Z X V class) (l s g d c t n k m h u b q set))
			#"(rbe_Basis W E l Ls Z ∧ rbe_Raw W l s g d c t n k m h) ∧ (related (ym_step W l m) s u ∧ u = ym_state (yb_set g (natv X) V) (ym_deps_set d (natv X) q) c u1 t n b) → ¬ ym_wrong u"
			(proof
				(eq #"f = yb_set g (natv X) V ∧ a = ym_deps_set d (natv X) q → (u = ym_state f a c u1 t n b ↔ u = ym_state (yb_set g (natv X) V) (ym_deps_set d (natv X) q) c u1 t n b)" (by congr))
				(!! opsUse f (La1i (ax_mp set_is_set yn_set_set)) @ !! opsUse a (La1i (ax_mp xSetS rbe_bindDeps))
					@ Lsyl rbe_flagSafe (iand (anwll anl) (iand (anwll anrl) (mpbird (Lsyl eq (iand anlr anr)) (anwll anrr)))))))
	))
