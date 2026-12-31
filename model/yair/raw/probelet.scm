(define-library (model yair raw probelet)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probeload) F) model/yair/raw/probeload:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probelet"))
		(import-unit F model/yair/raw/probeload:F)
		# A pure result and a false obligation both leave the actions alone
		(theorem F yc_probe_let_step ((P T L M R class) (g d c e t i x f l u s j set) (bound r set))
			#"yc_probe P T M t i u s j → ym_let_step P L R g d c e t i x f l u → ∃ r (ym_let_step P L R g d c e t i x f l r ∧ yc_alternate M t i s j r)"
			(proof
				(ok #"yc_probe P T M t i u s j → u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l → yc_alternate M t i s j u" (Lsyl (yc_alternate_quiet set_is_set) yc_probe_target))
				(pure #"yc_probe P T M t i u s j → ∃ v ∃ q (ym_pure P L f g d v q ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l) → ∃ r ((∃ v ∃ q (ym_pure P L f g d v q ∧ r = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l)) ∧ yc_alternate M t i s j r)" (!! yc_probe_ex v r (!! yc_probe_ex q r (!! yc_probe_and r (!! yc_probe_same r ok)))))
				(bad #"yc_probe P T M t i u s j → u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l → yc_alternate M t i s j u" (Lsyl (yc_alternate_quiet set_is_set) yc_probe_target))
				(wrong #"yc_probe P T M t i u s j → ∃ v ∃ q (ym_false P L f g v ∧ q = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l) → ∃ r ((∃ v ∃ q (ym_false P L f g v ∧ q = yq_false_deps f d ∧ r = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l)) ∧ yc_alternate M t i s j r)" (!! yc_probe_ex v r (!! yc_probe_ex q r (!! yc_probe_and r (!! yc_probe_same r bad)))))
				(load #"yc_probe P T M t i u s j → ∃ a ∃ k ∃ b ∃ o ∃ p yq_load_body R g d c e t i x f l u a k b o p → ∃ r ((∃ a ∃ k ∃ b ∃ o ∃ p yq_load_body R g d c e t i x f l r a k b o p) ∧ yc_alternate M t i s j r)" (!! yc_probe_ex a r (!! yc_probe_ex k r (!! yc_probe_ex b r (!! yc_probe_ex o r (!! yc_probe_ex p r (!! yc_probe_load_body r)))))))
				(all #"yc_probe P T M t i u s j → ∃ v ∃ q (ym_pure P L f g d v q ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l) ∨ ∃ v ∃ q (ym_false P L f g v ∧ q = yq_false_deps f d ∧ u = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l) ∨ ∃ a ∃ k ∃ b ∃ o ∃ p yq_load_body R g d c e t i x f l u a k b o p → ∃ r ((∃ v ∃ q (ym_pure P L f g d v q ∧ r = ym_state (yb_set g x v) (ym_deps_set d x q) c e t i l) ∨ ∃ v ∃ q (ym_false P L f g v ∧ q = yq_false_deps f d ∧ r = ym_state (yb_set g x v) (ym_deps_set d x q) c u1 t i l) ∨ ∃ a ∃ k ∃ b ∃ o ∃ p yq_load_body R g d c e t i x f l r a k b o p) ∧ yc_alternate M t i s j r)" (!! yc_probe_or r (!! yc_probe_or r pure wrong) load))
				all))
	))
