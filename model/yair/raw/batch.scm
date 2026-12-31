(define-library (model yair raw batch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw fields) F) model/yair/raw/fields:)
		(prefix (only (model yair raw tagfield) F) model/yair/raw/tagfield:)
		(prefix (only (model yair raw edges) F) model/yair/raw/edges:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batch"))
		(import-unit F model/yair/raw/fields:F)
		(import-unit F model/yair/raw/tagfield:F)
		(import-unit F model/yair/raw/edges:F)
		# The whole action list gives the graph at once
		(def F local yg_rows ((E M W class)) class
			(string-append "yg_pack E (yg_tid_field E) (yg_kind_field E M W) (yg_loc_field E M W) (yg_ord_field E M W) (yg_val_field E M W) "
				"(yg_edge_po E) (yg_edge_rf E M W) (yg_edge_mo E M W) (yg_edge_rmw E M W) (yg_excl_field E M W) "
				"(yg_edge_data E M W) (yg_edge_addr E M W) (yg_edge_ctrl E M W) (yg_edge_casdep E M W)"))
		(define F (congr-lemmas F '((yg_rows 3 #false))))
		(def F local yg_graph ((t set) (M W N class)) class #"yg_rows (yg_events t W N) M W")
		(def F local yg_batch ((G class) (t set) (M W N class)) wff #"G = yg_graph t M W N")
		(theorem F yg_batch_of ((G class) (t set) (M W N class)) #"G = yg_graph t M W N → yg_batch G t M W N" 'Lid)
		(theorem F yg_edge_bounded ((E R class) (r #"relation_on E R")) #"finite E → is_set R"
			'(sylc relation_on_is_set finite_is_set (La1i r)))
		(theorem F yg_rows_set ((E M W class)) #"finite E → is_set (yg_rows E M W)"
			'(yg_pack_set finite_is_set yg_tid_field_set yg_kind_field_set yg_loc_field_set yg_ord_field_set yg_val_field_set
				(yg_edge_bounded yg_edge_po_on) (yg_edge_bounded yg_edge_rf_on) (yg_edge_bounded yg_edge_mo_on) (yg_edge_bounded yg_edge_rmw_on)
				yg_excl_field_set (yg_edge_bounded yg_edge_data_on) (yg_edge_bounded yg_edge_addr_on) (yg_edge_bounded yg_edge_ctrl_on) (yg_edge_bounded yg_edge_casdep_on)))
		(theorem F yg_graph_set ((t set) (M W N class)) #"pNat N → is_set (yg_graph t M W N)" '(Lsyl yg_rows_set yg_events_finite))
		# Each projection below uses the event field itself as its domain
		(theorem F yg_batch_E ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_E G = yg_events t W N"
			'(mEqTrd (Lsyl congr_ex_E Lid) (La1i yg_E)))
		(theorem F yg_batch_finite ((G class) (t set) (M W N class)) #"yg_batch G t M W N → pNat N → finite (ex_E G)"
			'(exp (mpbird (Lsyl congr_finite (anwl yg_batch_E)) (anwr yg_events_finite))))
		(theorem F yg_batch_rows ((G class) (t set) (M W N class)) #"yg_batch G t M W N → G = yg_rows (ex_E G) M W"
			'(mEqTrd Lid (Lsyl congr_yg_rows (iand (opsSym yg_batch_E) (iand (La1i mEqId) (La1i mEqId))))))
		(define (project field getter)
			`(:steps
				(c ,(string-append "G = yg_rows (ex_E G) M W → " field " G = " field " (yg_rows (ex_E G) M W)") (by congr))
				(mEqTrd (Lsyl c yg_batch_rows) (La1i ,getter))))
		(theorem F yg_batch_tids ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_tids G = yg_tid_field (ex_E G)" (project "ex_tids" 'yg_tids))
		(theorem F yg_batch_kinds ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_kinds G = yg_kind_field (ex_E G) M W" (project "ex_kinds" 'yg_kinds))
		(theorem F yg_batch_locs ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_locs G = yg_loc_field (ex_E G) M W" (project "ex_locs" 'yg_locs))
		(theorem F yg_batch_ords ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_ords G = yg_ord_field (ex_E G) M W" (project "ex_ords" 'yg_ords))
		(theorem F yg_batch_vals ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_vals G = yg_val_field (ex_E G) M W" (project "ex_vals" 'yg_vals))
		(theorem F yg_batch_excls ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_excls G = yg_excl_field (ex_E G) M W" (project "ex_excls" 'yg_excls))
		(theorem F yg_batch_po ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_po G = yg_edge_po (ex_E G)" (project "ex_po" 'yg_po))
		(theorem F yg_batch_rf ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_rf G = yg_edge_rf (ex_E G) M W" (project "ex_rf" 'yg_rf))
		(theorem F yg_batch_mo ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_mo G = yg_edge_mo (ex_E G) M W" (project "ex_mo" 'yg_mo))
		(theorem F yg_batch_rmw ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ex_rmw G = yg_edge_rmw (ex_E G) M W" (project "ex_rmw" 'yg_rmw))
		(theorem F yg_batch_data ((G class) (t set) (M W N class)) #"yg_batch G t M W N → imm_data G = yg_edge_data (ex_E G) M W" (project "imm_data" 'yg_data))
		(theorem F yg_batch_addr ((G class) (t set) (M W N class)) #"yg_batch G t M W N → imm_addr G = yg_edge_addr (ex_E G) M W" (project "imm_addr" 'yg_addr))
		(theorem F yg_batch_ctrl ((G class) (t set) (M W N class)) #"yg_batch G t M W N → imm_ctrl G = yg_edge_ctrl (ex_E G) M W" (project "imm_ctrl" 'yg_ctrl))
		(theorem F yg_batch_casdep ((G class) (t set) (M W N class)) #"yg_batch G t M W N → imm_casdep G = yg_edge_casdep (ex_E G) M W" (project "imm_casdep" 'yg_casdep))
		(theorem F yg_batch_no_strong ((G class) (t set) (M W N class)) #"yg_batch G t M W N → ym_no_strong G" (project "imm_Wstrong" 'yg_Wstrong))
		# Transport the field specifications along the projection equalities
		(theorem F yg_project_label ((H wff) (G R S class) (e #"H → R = S") (p #"function_on (ex_E G) S ∧ domain_in (ex_E G) S")) #"H → label_on G R"
			'(mpbird (Lsyl congr_label_on (iand (La1i mEqId) e)) (La1i p)))
		(theorem F yg_batch_labels ((G class) (t set) (M W N class)) #"yg_batch G t M W N → wf_labels G"
			'(iand (iand (iand (iand (iand (yg_project_label yg_batch_tids yg_tid_field_on) (yg_project_label yg_batch_kinds yg_kind_field_on))
				(yg_project_label yg_batch_locs yg_loc_field_on)) (yg_project_label yg_batch_ords yg_ord_field_on))
				(yg_project_label yg_batch_vals yg_val_field_on)) (yg_project_label yg_batch_excls yg_excl_field_on)))
		(theorem F yg_project_value ((H wff) (E R S X class) (a set) (e #"H → R = S") (p #"a ∈ E → value S a = X")) #"H → a ∈ E → value R a = X"
			'(exp (mEqTrd (anwl (Lsyl congr_value (iand e (La1i mEqId)))) (anwr p))))
		(theorem F yg_batch_tid ((G class) (t set) (M W N class) (a set)) #"yg_batch G t M W N → a ∈ ex_E G → ex_tid G a = yc_left a"
			'(yg_project_value yg_batch_tids yg_tid_field_at))
		(theorem F yg_batch_kind ((G class) (t set) (M W N class) (a set)) #"yg_batch G t M W N → a ∈ ex_E G → ex_kind G a = yc_kind (yg_action M W a)"
			'(yg_project_value yg_batch_kinds yg_kind_field_at))
		(theorem F yg_batch_loc ((G class) (t set) (M W N class) (a set)) #"yg_batch G t M W N → a ∈ ex_E G → ex_loc G a = yc_loc (yg_action M W a)"
			'(yg_project_value yg_batch_locs yg_loc_field_at))
		(theorem F yg_batch_ord ((G class) (t set) (M W N class) (a set)) #"yg_batch G t M W N → a ∈ ex_E G → ex_ord G a = yc_ord (yg_action M W a)"
			'(yg_project_value yg_batch_ords yg_ord_field_at))
		(theorem F yg_batch_val ((G class) (t set) (M W N class) (a set)) #"yg_batch G t M W N → a ∈ ex_E G → ex_val G a = yc_val (yg_action M W a)"
			'(yg_project_value yg_batch_vals yg_val_field_at))
		(theorem F yg_batch_excl ((G class) (t set) (M W N class) (a set)) #"yg_batch G t M W N → a ∈ ex_E G → ex_excl G a = yc_excl (yg_action M W a)"
			'(yg_project_value yg_batch_excls yg_excl_field_at))
		(theorem F yg_project_edge ((H wff) (E R S class) (e #"H → R = S") (p #"relation_on E S")) #"H → relation_on E R"
			'(mpbird (Lsyl congr_relation_on (iand (La1i mEqId) e)) (La1i p)))
		(theorem F yg_batch_po_on ((G class) (t set) (M W N class)) #"yg_batch G t M W N → relation_on (ex_E G) (ex_po G)" '(yg_project_edge yg_batch_po yg_edge_po_on))
		(theorem F yg_batch_rf_on ((G class) (t set) (M W N class)) #"yg_batch G t M W N → relation_on (ex_E G) (ex_rf G)" '(yg_project_edge yg_batch_rf yg_edge_rf_on))
		(theorem F yg_batch_mo_on ((G class) (t set) (M W N class)) #"yg_batch G t M W N → relation_on (ex_E G) (ex_mo G)" '(yg_project_edge yg_batch_mo yg_edge_mo_on))
		(theorem F yg_batch_rmw_on ((G class) (t set) (M W N class)) #"yg_batch G t M W N → relation_on (ex_E G) (ex_rmw G)" '(yg_project_edge yg_batch_rmw yg_edge_rmw_on))
		(theorem F yg_batch_data_on ((G class) (t set) (M W N class)) #"yg_batch G t M W N → relation_on (ex_E G) (imm_data G)" '(yg_project_edge yg_batch_data yg_edge_data_on))
		(theorem F yg_batch_addr_on ((G class) (t set) (M W N class)) #"yg_batch G t M W N → relation_on (ex_E G) (imm_addr G)" '(yg_project_edge yg_batch_addr yg_edge_addr_on))
		(theorem F yg_batch_ctrl_on ((G class) (t set) (M W N class)) #"yg_batch G t M W N → relation_on (ex_E G) (imm_ctrl G)" '(yg_project_edge yg_batch_ctrl yg_edge_ctrl_on))
		(theorem F yg_batch_casdep_on ((G class) (t set) (M W N class)) #"yg_batch G t M W N → relation_on (ex_E G) (imm_casdep G)" '(yg_project_edge yg_batch_casdep yg_edge_casdep_on))))
