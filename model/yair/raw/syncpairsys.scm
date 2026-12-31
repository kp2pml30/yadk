(define-library (model yair raw syncpairsys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw syncpair) F) model/yair/raw/syncpair:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/syncpairsys"))
		(import-unit F model/yair/raw/syncpair:F)
		(theorem F yc_sync_space ((M W N Y A C class)) #"yc_sync M W N (ym_space_load Y A C) (ym_space_load Y A C)"
			(proof
				(h #"yc_sync M W N (ym_action (pair kind_read (pair ym_space (pair ord_acq (pair Y excl_yes)))) empty_class A C) (ym_action (pair kind_read (pair ym_space (pair ord_acq (pair Y excl_yes)))) empty_class A C)" (ax_mp (ax_mp mEqId orr) (yc_sync_special ym_space_set)))
				h))
		(theorem F yc_block_space_load ((M W N Y A C class))
			#"yc_block M W N (bytes_one (ym_space_load Y A C)) u1 (bytes_one (ym_space_load Y A C)) u1 u1"
			(proof
				(h #"is_set (ym_space_load Y A C)" ym_action_set)
				(ax_mp yc_sync_space (yc_block_one_one h h))))
		(theorem F yc_block_space ((M W N Y Z A C class))
			#"yc_block M W N (ym_two (ym_space_load Y A C) (ym_space_store Z A C)) u2 (ym_two (ym_space_load Y A C) (ym_space_store Z A C)) u2 u1"
			(proof
				(r #"is_set (ym_space_load Y A C)" ym_action_set)
				(w #"is_set (ym_space_store Z A C)" ym_action_set)
				(h #"¬ yc_kind (ym_action (pair kind_write (pair ym_space (pair ord_rel (pair Z excl_yes)))) empty_class A C) = kind_read" yc_write_not_read)
				(ax_mp h (ax_mp h (ax_mp yc_sync_space (yc_block_two_two r w r w))))))
		# The write event may change when its octets change
		(theorem F yc_block_emit ((M W N Y E F D C class)) #"yc_block M W N (ym_emit Y E D C) u2 (ym_emit Y F D C) u2 u1"
			(proof
				(r #"yc_sync M W N (ym_action (pair kind_read (pair ym_io (pair ord_rlx (pair Y excl_yes)))) empty_class empty_class C) (ym_action (pair kind_read (pair ym_io (pair ord_rlx (pair Y excl_yes)))) empty_class empty_class C)" (ax_mp (ax_mp mEqId orl) (yc_sync_special ym_io_set)))
				(a #"¬ yc_kind (ym_action (pair kind_write (pair ym_io (pair ord_rlx (pair (pr E Y) excl_yes)))) D empty_class C) = kind_read" yc_write_not_read)
				(b #"¬ yc_kind (ym_action (pair kind_write (pair ym_io (pair ord_rlx (pair (pr F Y) excl_yes)))) D empty_class C) = kind_read" yc_write_not_read)
				(ax_mp b (ax_mp a (ax_mp r (yc_block_two_two ym_action_set ym_action_set ym_action_set ym_action_set))))))
	))
