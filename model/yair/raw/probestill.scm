(define-library (model yair raw probestill)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probelift) F) model/yair/raw/probelift:)
		(prefix (only (model yair raw probeactions) F) model/yair/raw/probeactions:)
		(prefix (only (model yair raw transfer) F) model/yair/raw/transfer:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probestill"))
		(import-unit F model/yair/raw/probelift:F)
		(import-unit F model/yair/raw/probeactions:F)
		(import-unit F model/yair/raw/transfer:F)
		# Branches and jumps leave the action list alone
		(theorem F yc_probe_branch ((P T M class) (i u s j g d c e t k set) (bound r set))
			#"yc_probe P T M t i u s j → yq_branch g d c e t i k u → ∃ r (yq_branch g d c e t i k r ∧ yc_alternate M t i s j r)"
			(proof
				(q #"yc_probe P T M t i u s j → u = ym_state g d (union_class c (ym_deps d x)) e t i z → yc_alternate M t i s j u" (Lsyl (yc_alternate_quiet set_is_set) yc_probe_target))
				(b #"yc_probe P T M t i u s j → k = yb_branch x v l ∧ ∃ z ((yb_at g x (yb_bv u1) u1 ∧ z = v ∨ yb_at g x (yb_bv u1) mz ∧ z = l) ∧ u = ym_state g d (union_class c (ym_deps d x)) e t i z) → yc_alternate M t i s j u" (syl5 anr (!! opsElim z (syl5 anr q))))
				(h #"yc_probe P T M t i u s j → yq_branch g d c e t i k u → yc_alternate M t i s j u" (!! opsElim x (!! opsElim v (!! opsElim l b))))
				(p #"yc_probe P T M t i u s j ∧ yq_branch g d c e t i k u → yq_branch g d c e t i k u ∧ yc_alternate M t i s j u" (iand anr (imp h)))
				(a #"yc_probe P T M t i u s j ∧ yq_branch g d c e t i k u → ∃ r (yq_branch g d c e t i k r ∧ yc_alternate M t i s j r)" (by exi p u))
				(exp a)))
		(theorem F yc_probe_jump ((P T L M class) (i u s j g d c e t k set) (bound r set))
			#"yc_probe P T M t i u s j → yq_jump P L g d c e t i k u → ∃ r (yq_jump P L g d c e t i k r ∧ yc_alternate M t i s j r)"
			(proof
				(q #"yc_probe P T M t i u s j → u = ym_state (yb_args g a) (ym_deps_args d a) c e t i l → yc_alternate M t i s j u" (Lsyl (yc_alternate_quiet set_is_set) yc_probe_target))
				(v #"yc_probe P T M t i u s j → u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t i l → yc_alternate M t i s j u" (Lsyl (yc_alternate_quiet set_is_set) yc_probe_target))
				(both #"yc_probe P T M t i u s j → yb_argsOk g a ∧ (∃ b (k = yb_jump b a ∧ pr b (pr (yb_types (yb_args g a)) l) ∈ P ∧ u = ym_state (yb_args g a) (ym_deps_args d a) c e t i l) ∨ ∃ x ∃ w (k = yb_jumpInd x a ∧ (yb_at g x (yb_code (yb_types (yb_args g a))) w ∧ yb_blockAt P L (yb_types (yb_args g a)) w l) ∧ u = ym_state (yb_args g a) (ym_deps_args d a) (union_class c (ym_deps d x)) e t i l)) → yc_alternate M t i s j u"
					(syl5 anr (eord (!! opsElim b (syl5 anr q)) (!! opsElim x (!! opsElim w (syl5 anr v))))))
				(h #"yc_probe P T M t i u s j → yq_jump P L g d c e t i k u → yc_alternate M t i s j u" (!! opsElim a (!! opsElim l both)))
				(p #"yc_probe P T M t i u s j ∧ yq_jump P L g d c e t i k u → yq_jump P L g d c e t i k u ∧ yc_alternate M t i s j u" (iand anr (imp h)))
				(z #"yc_probe P T M t i u s j ∧ yq_jump P L g d c e t i k u → ∃ r (yq_jump P L g d c e t i k r ∧ yc_alternate M t i s j r)" (by exi p u))
				(exp z)))
		(theorem F yc_probe_still_block ((P T M W N G D C E A I K B class) (u s j set) (hk #"is_set K"))
			#"yc_probe P T M W N u s j → u = ym_state G D C E (bytes_cat W N A) (pAdd N I) K → yc_block M W N A I A I B → yc_alternate M W N s j u"
			'(sylc (yc_alternate_same hk) yc_probe_target yc_probe_seq))
		# The exit event reads only the trace
		(theorem F yc_probe_exit_step ((P T M class) (g d c e t i k u s j set) (bound r set))
			#"yc_probe P T M t i u s j → ym_exit_step g d c e t i k u → ∃ r (ym_exit_step g d c e t i k r ∧ yc_alternate M t i s j r)"
			(proof
				(q #"yc_probe P T M t i u s j → u = ym_state g d c e (bytes_cat t i (ym_emit y (linux_amd64_exitEvent x) (ym_deps d a) c)) (pAdd i u2) mz → yc_alternate M t i s j u" (exp (mpi yc_block_emit (imp (yc_probe_still_block ym_no_set)))))
				(b #"yc_probe P T M t i u s j → (k = linux_amd64_exit a ∧ yb_at g a (yb_bv u40) x) ∧ ym_running y ∧ u = ym_state g d c e (bytes_cat t i (ym_emit y (linux_amd64_exitEvent x) (ym_deps d a) c)) (pAdd i u2) mz → yc_alternate M t i s j u" (syl5 anr q))
				(h #"yc_probe P T M t i u s j → ym_exit_step g d c e t i k u → yc_alternate M t i s j u" (!! opsElim a (!! opsElim x (!! opsElim y b))))
				(p #"yc_probe P T M t i u s j ∧ ym_exit_step g d c e t i k u → ym_exit_step g d c e t i k u ∧ yc_alternate M t i s j u" (iand anr (imp h)))
				(z #"yc_probe P T M t i u s j ∧ ym_exit_step g d c e t i k u → ∃ r (ym_exit_step g d c e t i k r ∧ yc_alternate M t i s j r)" (by exi p u))
				(exp z)))
	))
