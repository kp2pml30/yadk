(define-library (model yair raw batchimm)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchsingle) F) model/yair/raw/batchsingle:)
		(prefix (only (model yair raw batchfits) F) model/yair/raw/batchfits:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchimm"))
		(import-unit F model/yair/raw/batchsingle:F)
		(import-unit F model/yair/raw/batchfits:F)
		# Every dependency has both ends on the thread, so the fit checks the whole relation
		(theorem F yg_dep_sub ((bound a b set) (H wff) (G T R V class)
				(r #"H → relation_on (ex_E G) R")
				(o #"H → related R a b → a ∈ ex_thread G T ∧ b ∈ ex_thread G T")
				(f #"H → a ∈ ex_thread G T ∧ b ∈ ex_thread G T → related R a b → a ∈ ex_R G ∧ (related (ex_po G) a b ∧ b ∈ V)"))
			#"H → R ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on V))"
			(proof
				(l #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on V))) a b ↔ a ∈ ex_R G ∧ related (compose (ex_po G) (identity_on V)) a b" related_identity_compose)
				(v #"related (compose (ex_po G) (identity_on V)) a b ↔ related (ex_po G) a b ∧ b ∈ V" related_compose_identity)
				(h #"H → related R a b → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on V))) a b" (by taut o f l v))
				(sylc (!! sub_of_related a b) r (!! iald a (!! iald b h)))))
		(theorem F yg_base_fit_ok ((G class) (t set) (M W N D C class))
			#"yg_base G t M W N ∧ ym_deps_ok D C W N → ym_deps_ok D C W N ∧ ym_fits G t W N (yg_number t N)"
			'(iand anr (imp yg_base_fits)))
		(theorem F yg_base_ctrl_sub ((G class) (t set) (M W N D C class))
			#"yg_base G t M W N ∧ ym_deps_ok D C W N → imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G)"
			(proof
				(r #"yg_base G t M W N ∧ ym_deps_ok D C W N → relation_on (ex_E G) (imm_ctrl G)" (anwl (Lsyl yg_batch_ctrl_on yg_base_batch)))
				(o #"yg_base G t M W N → related (imm_ctrl G) a b → a ∈ ex_thread G t ∧ b ∈ ex_thread G t" yg_base_ctrl_own)
				(f #"yg_base G t M W N ∧ ym_deps_ok D C W N → a ∈ ex_thread G t ∧ b ∈ ex_thread G t → related (imm_ctrl G) a b → a ∈ ex_R G ∧ related (ex_po G) a b" (Lsyl ym_fits_ctrl yg_base_fit_ok))
				(l #"related (compose (identity_on (ex_R G)) (ex_po G)) a b ↔ a ∈ ex_R G ∧ related (ex_po G) a b" related_identity_compose)
				(h #"yg_base G t M W N ∧ ym_deps_ok D C W N → related (imm_ctrl G) a b → related (compose (identity_on (ex_R G)) (ex_po G)) a b" (by taut o f l))
				(sylc (!! sub_of_related a b) r (!! iald a (!! iald b h)))))
		(theorem F yg_base_ctrl_po ((G class) (t set) (M W N D C class))
			#"yg_base G t M W N ∧ ym_deps_ok D C W N → compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G"
			(proof
				(o #"yg_base G t M W N → related (imm_ctrl G) a b → a ∈ ex_thread G t ∧ b ∈ ex_thread G t" yg_base_ctrl_own)
				(p #"yg_base G t M W N → related (ex_po G) b e → e ∈ ex_thread G t" yg_base_po_target)
				(f #"yg_base G t M W N ∧ ym_deps_ok D C W N → a ∈ ex_thread G t ∧ b ∈ ex_thread G t ∧ e ∈ ex_thread G t → related (imm_ctrl G) a b ∧ related (ex_po G) b e → related (imm_ctrl G) a e" (Lsyl ym_fits_ctrl_po yg_base_fit_ok))
				(h #"yg_base G t M W N ∧ ym_deps_ok D C W N → related (imm_ctrl G) a b → related (ex_po G) b e → related (imm_ctrl G) a e" (by taut o p f))
				(Lsyl (!! compose_sub a e) (!! iald a (!! iald e (!! within_chain b h))))))
		(theorem F yg_base_wf_deps ((G class) (t set) (M W N D C class))
			#"yg_base G t M W N ∧ ym_deps_ok D C W N → imm_wf_deps G"
			(proof
				(r #"yg_base G t M W N ∧ ym_deps_ok D C W N → yg_batch G t M W N" (anwl yg_base_batch))
				(f #"yg_base G t M W N ∧ ym_deps_ok D C W N → ym_deps_ok D C W N ∧ ym_fits G t W N (yg_number t N)" yg_base_fit_ok)
				(d #"yg_base G t M W N ∧ ym_deps_ok D C W N → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))"
					(!! yg_dep_sub a b (Lsyl yg_batch_data_on r) (anwl yg_base_data_own) (Lsyl ym_fits_data f)))
				(q #"yg_base G t M W N ∧ ym_deps_ok D C W N → imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))"
					(!! yg_dep_sub a b (Lsyl yg_batch_addr_on r) (anwl yg_base_addr_own) (Lsyl ym_fits_addr f)))
				(c #"yg_base G t M W N ∧ ym_deps_ok D C W N → imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))"
					(!! yg_dep_sub a b (Lsyl yg_batch_casdep_on r) (anwl yg_base_casdep_own) (sylc ym_fits_casdep (Lsyl yg_batch_labels r) f)))
				(iand (iand (iand d q) (iand yg_base_ctrl_sub yg_base_ctrl_po)) c)))
		(theorem F yg_base_wf_strong ((G class) (t set) (M W N class)) #"yg_base G t M W N → imm_wf_strong G"
			(proof
				(e #"yg_base G t M W N → imm_Wstrong G = empty_class" (Lsyl yg_batch_no_strong yg_base_batch))
				(c #"imm_Wstrong G = empty_class → (a ∈ imm_Wstrong G ↔ a ∈ empty_class)" (by congr))
				(n #"¬ a ∈ empty_class" in_empty)
				(h #"yg_base G t M W N → a ∈ imm_Wstrong G → ∃ b related (ex_rmw G) b a" (by taut e c n))
				(!! iald a h)))
		(theorem F yg_base_init_mode ((G class) (t set) (M W N class) (a set))
			#"yg_base G t M W N → a ∈ ex_init G → ex_ord G a = ord_na"
			(proof
				(e #"yg_base G t M W N → a ∈ ex_E G → ex_ord G a = yc_ord (yg_action M W a)" (Lsyl yg_batch_ord yg_base_batch))
				(i #"yg_base G t M W N → a ∈ ex_init G → yc_ord (yg_action M W a) = ord_na" (syl6 (Lsyl anr anll) yg_base_init_action))
				(exp (mEqTrd (imp (syl5 (Lsyl anl (bi1i in_ex_init)) e)) (imp i)))))
		(theorem F yg_fence_mode ((O class)) #"ym_fence_order O → at_least_acq O ∨ at_least_rel O"
			(proof (by taut (ym_fence_order O) (at_least_acq O) (at_least_rel O))))
		(theorem F yg_base_fence_mode ((G class) (t set) (M W N class) (a set))
			#"yg_base G t M W N → a ∈ ex_F G → at_least_acq (ex_ord G a) ∨ at_least_rel (ex_ord G a)"
			(proof
				(m #"a ∈ ex_F G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence" in_ex_F)
				(k #"yg_base G t M W N → a ∈ ex_E G → (ex_kind G a = kind_fence ↔ yc_kind (yg_action M W a) = kind_fence)" (syl6 Teqeq1 yg_base_kind))
				(v #"yg_base G t M W N → a ∈ ex_E G → yc_kind (yg_action M W a) = kind_fence → ym_fence_order (yc_ord (yg_action M W a))" (syl6 yc_valid_fence yg_base_valid))
				(h #"yg_base G t M W N → a ∈ ex_F G → ym_fence_order (yc_ord (yg_action M W a))" (by taut m k v))
				(o #"yg_base G t M W N → a ∈ ex_F G → at_least_acq (yc_ord (yg_action M W a)) ∨ at_least_rel (yc_ord (yg_action M W a))" (syl6 yg_fence_mode h))
				(e #"yg_base G t M W N → a ∈ ex_E G → ex_ord G a = yc_ord (yg_action M W a)" (Lsyl yg_batch_ord yg_base_batch))
				(c #"ex_ord G a = yc_ord (yg_action M W a) → (at_least_acq (ex_ord G a) ∨ at_least_rel (ex_ord G a) ↔ at_least_acq (yc_ord (yg_action M W a)) ∨ at_least_rel (yc_ord (yg_action M W a)))" (by congr))
				(by taut m o e c)))
		(theorem F yg_base_wf_modes ((G class) (t set) (M W N class)) #"yg_base G t M W N → imm_wf_modes G"
			'(iand (!! iald a (syl6 orl yg_base_init_mode)) (!! iald a yg_base_fence_mode)))
		(theorem F yg_base_imm ((G class) (t set) (M W N D C class)) #"yg_base G t M W N → ym_deps_ok D C W N → imm_wf G"
			'(exp (iand (iand (iand (anwl yg_base_wf) yg_base_wf_deps) (anwl yg_base_wf_strong)) (anwl yg_base_wf_modes))))))
