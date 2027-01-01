(define-library (backend baseline proof raw-elf-progress)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-domain) F) backend/baseline/proof/raw-elf-domain:)
		(prefix (only (backend baseline proof raw-elf-exclude) F) backend/baseline/proof/raw-elf-exclude:)
		(prefix (only (model yair raw widen) F) model/yair/raw/widen:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-progress"))
		(import-unit F backend/baseline/proof/raw-elf-domain:F)
		(import-unit F backend/baseline/proof/raw-elf-exclude:F)
		(import-unit F model/yair/raw/widen:F)

		(theorem F rbe_nonstop ((P L M class) (s a d c e w n k set) (bound u set))
			#"s = ym_state a d c e w n k ∧ ¬ k = mz → ¬ ym_stuck P L M s → ∃ u related (ym_step P L M) s u"
			(proof
				(q #"s = ym_state a d c e w n k → s = ym_state g f j p v i mz → k = mz" (exp (opsSym (Lsyl anr (Lsyl (ym_state_sets ym_no_set) (mEqTrd (opsSym anr) anl))))))
				(r #"s = ym_state a d c e w n k → (∃ g ∃ f ∃ j ∃ p ∃ v ∃ i s = ym_state g f j p v i mz) → k = mz" (!! opsElim g @ !! opsElim f @ !! opsElim j @ !! opsElim p @ !! opsElim v @ !! opsElim i q))
				(y #"ym_stuck P L M s ↔ ¬ (∃ u related (ym_step P L M) s u) ∧ ¬ (∃ g ∃ f ∃ j ∃ p ∃ v ∃ i s = ym_state g f j p v i mz)" biid)
				(by taut r y)))
		(theorem F rbe_widenEdge ((P L U V class) (s set) (bound u set))
			#"ym_domain U ⊆ ym_domain V → (∃ u related (ym_step P L U) s u) → ∃ u related (ym_step P L V) s u"
			'(!! eximd u yc_widen_step))
		(theorem F pub rbe_progress ((P class) (l t b s m h a d c e w n k set) (bound u set))
			#"ym_wf P (adjoin_class empty_class (pair t b)) empty_class ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) empty_class → ((yq_at P l b empty_class s m h ∧ s = ym_state a d c e w n k) ∧ rbe_Past w m) ∧ ¬ k = mz → ∃ u related (ym_step P l m) s u"
			(let* ((graph '(sylc (!! rbe_realizeDomain g f) anl anrl))
					(state '(iand (Lsyl anlr anrl) anrr))
					(safe '(sylc rbe_soloSafe (Lsyl yc_safe_of anll) (Lsyl anll anr)))
					(edge `(sylc (!! rbe_nonstop u) (anwl ,state) (Lsyl anl ,safe))))
				`(exp @ Lmpd ,graph @ !! opsElim g @ !! opsElim f @ exp @ sylc (!! rbe_widenEdge u) anrr ,edge)))
		(theorem F pub rbe_rawProgress ((P class) (l s a d c w n k m h set) (bound u set))
			#"ym_wf P (adjoin_class empty_class (pair u1 mz)) empty_class ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair u1 mz)) empty_class → rbe_Raw P l s a d c w n k m h ∧ ¬ k = mz → ∃ u related (ym_step P l m) s u"
			(proof
				(one #"is_set u1" (xSetN tu1))
				(safe #"t = u1 ∧ b = mz → ((ym_wf P (adjoin_class empty_class (pair t b)) empty_class ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) empty_class) ↔ (ym_wf P (adjoin_class empty_class (pair u1 mz)) empty_class ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair u1 mz)) empty_class))" (by congr))
				(raw #"b = mz → ((yq_at P l b empty_class s m h ∧ s = ym_state a d c b w n k) ↔ (yq_at P l mz empty_class s m h ∧ s = ym_state a d c mz w n k))" (by congr))
				(exp @ !! opsUse t (La1i one) @ !! opsUse b (La1i ym_no_set) @ sylc (!! rbe_progress u)
					(mpbird (Lsyl safe (iand anlr anr)) (Lsyl anl anll))
					(Lsyl (iand (iand (mpbird (Lsyl raw anr) (Lsyl (iand (Lsyl anl rbe_rawReached) (Lsyl anl rbe_rawState)) anll))
						(Lsyl anr (Lsyl rbe_rawMemory anll))) anlr) (iand (Lsyl anr anll) anr)))))
	))
