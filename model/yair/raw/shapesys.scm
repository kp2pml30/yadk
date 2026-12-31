(define-library (model yair raw shapesys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw shapelist) F) model/yair/raw/shapelist:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/shapesys"))
		(import-unit F model/yair/raw/shapelist:F)
		(theorem F yc_shape_fence ((C class) (o set))
			#"ym_fence_order o → yc_shape (bytes_one (ym_action (ym_label_fence o) empty_class empty_class C)) u1"
			(proof
				(k #"¬ kind_read = kind_write ∧ ¬ kind_read = kind_fence ∧ ¬ kind_write = kind_fence" kinds_differ)
				(r #"kind_fence = kind_read → kind_read = kind_fence" (opsSym Lid))
				(w #"kind_fence = kind_write → kind_write = kind_fence" (opsSym Lid))
				(e #"excl_no = excl_no" mEqId)
				(v #"ym_fence_order o → yc_valid_label kind_fence mz o mz excl_no" (by taut k r w e (ym_fence_order o) (is_order o) (yc_access_kind kind_fence) (yc_valid_label kind_fence mz o mz excl_no)))
				(j #"yc_valid_label kind_fence mz o mz excl_no → yc_valid (ym_action (ym_label kind_fence mz o mz) empty_class empty_class C) ∧ ¬ yc_wex (ym_action (ym_label kind_fence mz o mz) empty_class empty_class C)" (yc_plain_label ym_fence_set ym_no_set set_is_set ym_no_set))
				(a #"ym_fence_order o → yc_shape (bytes_one (ym_action (ym_label kind_fence mz o mz) empty_class empty_class C)) u1" (Lsyl (ax_mp ym_action_set yc_shape_one) (Lsyl j v)))
				a))
		(theorem F yc_valid_ex ((T L O X D Q C class) (ht #"is_set T") (hl #"is_set L") (ho #"is_set O") (hx #"is_set X"))
			#"yc_access_kind T → yc_access_order O ∧ yc_typed L X → yc_valid (ym_action (ym_label_ex T L O X) D Q C)"
			(proof
				(e #"excl_yes = excl_yes" mEqId)
				(v #"yc_access_kind T ∧ (yc_access_order O ∧ yc_typed L X) → yc_valid_label T L O X excl_yes" (by taut e (yc_access_order O) (yc_valid_label T L O X excl_yes)))
				(a #"yc_valid_label T L O X excl_yes → yc_valid (ym_action (pair T (pair L (pair O (pair X excl_yes)))) D Q C)" (yc_valid_of ht hl ho hx ym_yes_set))
				(exp (Lsyl a v))))
		(theorem F yc_ex_read ((L O X D Q C class) (hl #"is_set L") (ho #"is_set O") (hx #"is_set X"))
			#"yc_rex (ym_action (ym_label_ex kind_read L O X) D Q C)"
			(proof
				(k #"yc_kind (ym_action (pair kind_read (pair L (pair O (pair X excl_yes)))) D Q C) = kind_read" (yc_kind_of ym_read_set))
				(e #"yc_excl (ym_action (pair kind_read (pair L (pair O (pair X excl_yes)))) D Q C) = excl_yes" (yc_excl_of ym_read_set hl ho hx ym_yes_set))
				(iani k e)))
		(theorem F yc_ex_write ((L O X D Q C class) (hl #"is_set L") (ho #"is_set O") (hx #"is_set X"))
			#"yc_wex (ym_action (ym_label_ex kind_write L O X) D Q C)"
			(proof
				(k #"yc_kind (ym_action (pair kind_write (pair L (pair O (pair X excl_yes)))) D Q C) = kind_write" (yc_kind_of ym_write_set))
				(e #"yc_excl (ym_action (pair kind_write (pair L (pair O (pair X excl_yes)))) D Q C) = excl_yes" (yc_excl_of ym_write_set hl ho hx ym_yes_set))
				(iani k e)))
		(theorem F yc_shape_ex_one ((L O X D Q C class) (hl #"is_set L") (ho #"is_set O") (hx #"is_set X"))
			#"yc_access_order O ∧ yc_typed L X → yc_shape (bytes_one (ym_action (ym_label_ex kind_read L O X) D Q C)) u1"
			(proof
				(k #"yc_access_kind kind_read" (ax_mp mEqId orl))
				(v #"yc_access_order O ∧ yc_typed L X → yc_valid (ym_action (ym_label_ex kind_read L O X) D Q C)" (ax_mp k (yc_valid_ex ym_read_set hl ho hx)))
				(n #"¬ yc_wex (ym_action (ym_label_ex kind_read L O X) D Q C)" (ax_mp (yc_ex_read hl ho hx) yc_rex_not_wex))
				(Lsyl (ax_mp ym_action_set yc_shape_one) (iand v (La1i n)))))
		# The two halves share a location but need not have the same dependencies
		(theorem F yc_shape_ex_pair ((L R W X Y D H Q C class) (hl #"is_set L") (hr #"is_set R") (hw #"is_set W") (hx #"is_set X") (hy #"is_set Y"))
			#"(yc_access_order R ∧ yc_typed L X) ∧ (yc_access_order W ∧ yc_typed L Y) → yc_shape (ym_two (ym_action (ym_label_ex kind_read L R X) D Q C) (ym_action (ym_label_ex kind_write L W Y) H Q C)) u2"
			(proof
				(k #"yc_access_kind kind_read" (ax_mp mEqId orl))
				(j #"yc_access_kind kind_write" (ax_mp mEqId orr))
				(r #"yc_access_order R ∧ yc_typed L X → yc_valid (ym_action (ym_label_ex kind_read L R X) D Q C)" (ax_mp k (yc_valid_ex ym_read_set hl hr hx)))
				(w #"yc_access_order W ∧ yc_typed L Y → yc_valid (ym_action (ym_label_ex kind_write L W Y) H Q C)" (ax_mp j (yc_valid_ex ym_write_set hl hw hy)))
				(l #"yc_loc (ym_action (pair kind_read (pair L (pair R (pair X excl_yes)))) D Q C) = L" (yc_loc_of ym_read_set hl))
				(m #"yc_loc (ym_action (pair kind_write (pair L (pair W (pair Y excl_yes)))) H Q C) = L" (yc_loc_of ym_write_set hl))
				(b #"yc_loc (ym_action (ym_label_ex kind_read L R X) D Q C) = yc_loc (ym_action (ym_label_ex kind_write L W Y) H Q C)" (ax_mp m (ax_mp l Teqtr4)))
				(p #"yc_rex (ym_action (ym_label_ex kind_read L R X) D Q C) ∧ yc_wex (ym_action (ym_label_ex kind_write L W Y) H Q C) ∧ yc_loc (ym_action (ym_label_ex kind_read L R X) D Q C) = yc_loc (ym_action (ym_label_ex kind_write L W Y) H Q C)" (iani (iani (yc_ex_read hl hr hx) (yc_ex_write hl hw hy)) b))
				(Lmpd (La1i p) (Lsyl (ax_mp (iani ym_action_set ym_action_set) yc_shape_two) (anim r w)))))
		(theorem F yc_acq_order () #"yc_access_order ord_acq" '(ax_mp (ax_mp (ax_mp mEqId orr) orl) yc_access_order_of))
		(theorem F yc_rel_order () #"yc_access_order ord_rel" '(ax_mp (ax_mp mEqId orr) yc_access_order_of))
		(theorem F yc_rlx_order () #"yc_access_order ord_rlx" '(ax_mp (ax_mp (ax_mp (ax_mp mEqId orr) orl) orl) yc_access_order_of))
		(theorem F yc_shape_space_load ((A C class) (y set)) #"yc_shape (bytes_one (ym_space_load y A C)) u1"
			(proof
				(v #"yc_shape (bytes_one (ym_action (ym_label_ex kind_read ym_space ord_acq y) empty_class A C)) u1" (ax_mp (iani yc_acq_order yc_typed_space) (yc_shape_ex_one ym_space_set ym_acq_set set_is_set)))
				v))
		(theorem F yc_shape_space ((A C class) (y z set)) #"yc_shape (ym_two (ym_space_load y A C) (ym_space_store z A C)) u2"
			(proof
				(v #"yc_shape (ym_two (ym_action (ym_label_ex kind_read ym_space ord_acq y) empty_class A C) (ym_action (ym_label_ex kind_write ym_space ord_rel z) empty_class A C)) u2"
					(ax_mp (iani (iani yc_acq_order yc_typed_space) (iani yc_rel_order yc_typed_space)) (yc_shape_ex_pair ym_space_set ym_acq_set ym_rel_set set_is_set set_is_set)))
				v))
		(theorem F yc_shape_emit ((E D C class) (y set)) #"yc_shape (ym_emit y E D C) u2"
			(proof
				(v #"yc_shape (ym_two (ym_action (ym_label_ex kind_read ym_io ord_rlx y) empty_class empty_class C) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pair E y)) D empty_class C)) u2"
					(ax_mp (iani (iani yc_rlx_order yc_typed_io) (iani yc_rlx_order yc_typed_io)) (yc_shape_ex_pair ym_io_set ym_rlx_set ym_rlx_set set_is_set ym_pair_set)))
				v))
	))
