(define-library (backend baseline proof raw-elf-raw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw bodies) F) model/yair/raw/bodies:)
		(prefix (only (model yair raw pack) F) model/yair/raw/pack:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-raw"))
		(import-unit F model/yair/raw/bodies:F)
		(import-unit F model/yair/raw/pack:F)

		(def F rbe_Clean ((M class) (dummy a v set)) wff
			#"yi_memory M ∧ ∀ a ∀ v (bytes_at M a v → word_below word_mod64 a ∧ word_below word_mod8 v)")
		(def F rbe_Past ((T M class) (dummy i z o b e d a c set)) wff
			#"ym_domain empty_class ⊆ ym_domain M ∧ ∀ i ∀ z ∀ o ∀ b ∀ e ∀ d ∀ a ∀ c ((bytes_at T i z ∧ z = ym_action (pair kind_write (pair ym_space (pair o (pair b e)))) d a c) → b ⊆ ym_domain M)")
		(def F rbe_Raw ((W L class) (s g d c t n k m h set)) wff
			#"((s = ym_state g d c mz t n k ∧ ym_inv s) ∧ (yq_at W L mz empty_class s m h ∧ ym_running h)) ∧ (rbe_Clean m ∧ rbe_Past t m)")
		(theorem F pub rbe_rawI ((G wff) (W L class) (s g d c t n k m h set)
				(hs #"G → s = ym_state g d c mz t n k") (hi #"G → ym_inv s")
				(ha #"G → yq_at W L mz empty_class s m h") (hr #"G → ym_running h")
				(hm #"G → rbe_Clean m") (hp #"G → rbe_Past t m"))
			#"G → rbe_Raw W L s g d c t n k m h" '(iand (iand (iand hs hi) (iand ha hr)) (iand hm hp)))
		(theorem F pub rbe_rawState ((W L class) (s g d c t n k m h set))
			#"rbe_Raw W L s g d c t n k m h → s = ym_state g d c mz t n k ∧ ym_inv s" 'anll)
		(theorem F pub rbe_rawReached ((W L class) (s g d c t n k m h set))
			#"rbe_Raw W L s g d c t n k m h → yq_at W L mz empty_class s m h ∧ ym_running h" 'anlr)
		(theorem F pub rbe_rawMemory ((W L class) (s g d c t n k m h set))
			#"rbe_Raw W L s g d c t n k m h → rbe_Clean m ∧ rbe_Past t m" 'anr)

		(theorem F rbe_noByte ((i v set)) #"¬ bytes_at empty_class i v" '(mt (bi1i xEdge) not_in_empty))
		(theorem F rbe_cleanStart ((z set)) #"z = empty_class → rbe_Clean z"
			(proof
				(pair #"T. → p ∈ empty_class → ∃ a ∃ v p = pair a v" (a1i (sylc absurd (La1i in_empty) Lid)))
				(mem #"T. → yi_memory empty_class" (iand (!! iald p pair) (La1i yi_env_empty)))
				(oct #"T. → bytes_at empty_class a v → word_below word_mod64 a ∧ word_below word_mod8 v" (a1i (sylc absurd (La1i rbe_noByte) Lid)))
				(clean #"T. → rbe_Clean empty_class" (iand mem (!! iald a (!! iald v oct))))
				(eq #"z = empty_class → (rbe_Clean z ↔ rbe_Clean empty_class)" (by congr))
				(mpbird eq (La1i (ax_mp tru clean)))))
		(theorem F rbe_pastStart ((z set)) #"z = empty_class → rbe_Past z z"
			(proof
				(none #"T. → (bytes_at empty_class i v ∧ v = ym_action (pair kind_write (pair ym_space (pair o (pair b e)))) d a c) → b ⊆ ym_domain empty_class" (a1i (sylc absurd (La1i rbe_noByte) anl)))
				(past #"T. → rbe_Past empty_class empty_class" (iand (La1i sub_refl) (!! iald i @ !! iald v @ !! iald o @ !! iald b @ !! iald e @ !! iald d @ !! iald a @ !! iald c none)))
				(eq #"z = empty_class → (rbe_Past z z ↔ rbe_Past empty_class empty_class)" (by congr))
				(mpbird eq (La1i (ax_mp tru past)))))
		(theorem F pub rbe_rawStart ((W L class) (k s z h set))
			#"(pr mz (pr mz k) ∈ W ∧ s = ym_start k) ∧ (z = empty_class ∧ h = mz) → rbe_Raw W L s z z z z h k z h"
			(proof
				(eq #"z = empty_class ∧ h = mz → (s = ym_state z z z mz z h k ↔ s = ym_state empty_class empty_class empty_class mz empty_class mz k)" (by congr))
				(rbe_rawI (mpbird (Lsyl eq anr) anlr) (Lsyl ym_inv_start anlr)
					(Lmpd anr (sylc yq_at_start anll anlr)) (Lsyl yi_running_mz anrr)
					(Lsyl rbe_cleanStart anrl) (Lsyl rbe_pastStart anrl))))
	))
