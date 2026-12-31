(define-library (model yair raw batchfitsedges)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchpo) F) model/yair/raw/batchpo:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchfitsedges"))
		(import-unit F model/yair/raw/batchpo:F)
		# The two non-init guards put both ends in the one thread
		(theorem F yg_fit_edge ((G class) (t set) (M W N R S class) (a b set) (p wff)
				(e #"yg_batch G t M W N → R = S")
				(m #"related S a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ((¬ yc_left a = tid_init ∧ ¬ yc_left b = tid_init) ∧ p)"))
			#"yg_base G t M W N → (related R a b ↔ (a ∈ ex_thread G t ∧ b ∈ ex_thread G t) ∧ p)"
			(proof
				(c #"R = S → (related R a b ↔ related S a b)" (by congr))
				(r #"yg_base G t M W N → (related R a b ↔ related S a b)" (Lsyl c (Lsyl e yg_base_batch)))
				(x #"yg_base G t M W N → (a ∈ ex_thread G t ↔ a ∈ ex_E G ∧ ¬ yc_left a = tid_init)" yg_base_in_own)
				(y #"yg_base G t M W N → (b ∈ ex_thread G t ↔ b ∈ ex_E G ∧ ¬ yc_left b = tid_init)" yg_base_in_own)
				(by taut r m x y)))
		(theorem F yg_fit_data_edge ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → (related (imm_data G) a b ↔ (a ∈ ex_thread G t ∧ b ∈ ex_thread G t) ∧ (yc_right a ∈ yc_data (yg_action M W b) ∧ ¬ yc_kind (yg_action M W b) = kind_read))"
			'(yg_fit_edge yg_batch_data (bitr yg_edge_data_at (aneq2i anass))))
		(theorem F yg_fit_casdep_edge ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → (related (imm_casdep G) a b ↔ (a ∈ ex_thread G t ∧ b ∈ ex_thread G t) ∧ (yc_right a ∈ yc_data (yg_action M W b) ∧ yc_kind (yg_action M W b) = kind_read))"
			'(yg_fit_edge yg_batch_casdep (bitr yg_edge_casdep_at (aneq2i anass))))
		(theorem F yg_fit_addr_edge ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → (related (imm_addr G) a b ↔ (a ∈ ex_thread G t ∧ b ∈ ex_thread G t) ∧ yc_right a ∈ yc_addr (yg_action M W b))"
			'(yg_fit_edge yg_batch_addr yg_edge_addr_at))
		(theorem F yg_fit_ctrl_edge ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → (related (imm_ctrl G) a b ↔ (a ∈ ex_thread G t ∧ b ∈ ex_thread G t) ∧ yc_right a ∈ yc_ctrl (yg_action M W b))"
			'(yg_fit_edge yg_batch_ctrl yg_edge_ctrl_at))
		(theorem F yg_base_data_own ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → related (imm_data G) a b → a ∈ ex_thread G t ∧ b ∈ ex_thread G t"
			'(syl6 anl (bi1d yg_fit_data_edge)))
		(theorem F yg_base_casdep_own ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → related (imm_casdep G) a b → a ∈ ex_thread G t ∧ b ∈ ex_thread G t"
			'(syl6 anl (bi1d yg_fit_casdep_edge)))
		(theorem F yg_base_addr_own ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → related (imm_addr G) a b → a ∈ ex_thread G t ∧ b ∈ ex_thread G t"
			'(syl6 anl (bi1d yg_fit_addr_edge)))
		(theorem F yg_base_ctrl_own ((G class) (t set) (M W N class) (a b set))
			#"yg_base G t M W N → related (imm_ctrl G) a b → a ∈ ex_thread G t ∧ b ∈ ex_thread G t"
			'(syl6 anl (bi1d yg_fit_ctrl_edge)))
		# The first dependency field of a read gives casdep, not data
		(def F local yg_fit_deps ((G D Q C class) (a j b set)) wff
			#"((related (imm_data G) b a ↔ j ∈ D ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ D ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ Q) ∧ (related (imm_ctrl G) b a ↔ j ∈ C)")
		(theorem F yg_fit_deps_own ((G class) (t set) (M W N class) (a j b set))
			#"yg_base G t M W N → (b ∈ ex_thread G t ∧ a ∈ ex_thread G t) ∧ yc_right b = j → yg_fit_deps G (yc_data (yg_action M W a)) (yc_addr (yg_action M W a)) (yc_ctrl (yg_action M W a)) a j b"
			(proof
				(r #"yg_base G t M W N → (a ∈ ex_R G ↔ a ∈ ex_E G ∧ yc_kind (yg_action M W a) = kind_read)" yg_base_R)
				(e #"a ∈ ex_thread G t → a ∈ ex_E G" (Lsyl anl (bi1i in_ex_thread)))
				(d #"yg_base G t M W N → (related (imm_data G) b a ↔ (b ∈ ex_thread G t ∧ a ∈ ex_thread G t) ∧ (yc_right b ∈ yc_data (yg_action M W a) ∧ ¬ yc_kind (yg_action M W a) = kind_read))" yg_fit_data_edge)
				(k #"yg_base G t M W N → (related (imm_casdep G) b a ↔ (b ∈ ex_thread G t ∧ a ∈ ex_thread G t) ∧ (yc_right b ∈ yc_data (yg_action M W a) ∧ yc_kind (yg_action M W a) = kind_read))" yg_fit_casdep_edge)
				(q #"yg_base G t M W N → (related (imm_addr G) b a ↔ (b ∈ ex_thread G t ∧ a ∈ ex_thread G t) ∧ yc_right b ∈ yc_addr (yg_action M W a))" yg_fit_addr_edge)
				(c #"yg_base G t M W N → (related (imm_ctrl G) b a ↔ (b ∈ ex_thread G t ∧ a ∈ ex_thread G t) ∧ yc_right b ∈ yc_ctrl (yg_action M W a))" yg_fit_ctrl_edge)
				(x #"yc_right b = j → (yc_right b ∈ yc_data (yg_action M W a) ↔ j ∈ yc_data (yg_action M W a))" (by congr))
				(y #"yc_right b = j → (yc_right b ∈ yc_addr (yg_action M W a) ↔ j ∈ yc_addr (yg_action M W a))" (by congr))
				(z #"yc_right b = j → (yc_right b ∈ yc_ctrl (yg_action M W a) ↔ j ∈ yc_ctrl (yg_action M W a))" (by congr))
				(by taut r e d k q c x y z (yg_fit_deps G (yc_data (yg_action M W a)) (yc_addr (yg_action M W a)) (yc_ctrl (yg_action M W a)) a j b))))
		(theorem F yg_fit_deps_at ((G class) (t set) (M W N class) (a j b set))
			#"yg_base G t M W N ∧ a ∈ ex_thread G t → bytes_at (yg_number t N) j b → yg_fit_deps G (yc_data (yg_action M W a)) (yc_addr (yg_action M W a)) (yc_ctrl (yg_action M W a)) a j b"
			(proof
				(n #"bytes_at (yg_number t N) j b → word_below N j ∧ b = pair t j" (bi1i yg_number_at))
				(o #"yg_base G t M W N → bytes_at (yg_number t N) j b → b ∈ ex_thread G t" (syl5 n yg_base_own_at))
				(i #"b = pair t j → yc_right b = j" (mEqTrd congr_yc_right (La1i (anri yc_pair_parts))))
				(exp (sylc yg_fit_deps_own anll (iand (iand (sylc o anll anr) anlr) (anwr (Lsyl i (anrd n))))))))
	))
