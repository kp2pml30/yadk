(define-library (model yair raw syncacts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw blockcat) F) model/yair/raw/blockcat:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/syncacts"))
		(import-unit F model/yair/raw/blockcat:F)
		# The old read fixes the location but need not give the last value
		(theorem F yc_sync_last ((M W N A B L Y class)
				(a #"yc_kind A = kind_read") (b #"yc_kind B = kind_read")
				(l #"yc_loc A = L") (r #"yc_loc B = L") (v #"yc_val B = Y"))
			#"yc_last M W N L Y → yc_sync M W N A B"
			(proof
				(s #"yc_kind A = kind_read ∧ yc_kind B = kind_read ∧ yc_loc A = yc_loc B" (iani (iani a b) (ax_mp r (ax_mp l Teqtr4))))
				(c #"yc_loc B = L ∧ yc_val B = Y → (yc_last M W N (yc_loc B) (yc_val B) ↔ yc_last M W N L Y)" (by congr))
				(Lsyl (ax_mp s yc_sync_of) (orld (bi2i (ax_mp (iani r v) c))))))
		(theorem F yc_sync_read ((M W N L P X F D Q C O Y E H A B class)
				(hl #"is_set L") (ho #"is_set O") (hy #"is_set Y") (he #"is_set E"))
			#"yc_last M W N L Y → yc_sync M W N (ym_action (pair kind_read (pair L (pair P (pair X F)))) D Q C) (ym_action (pair kind_read (pair L (pair O (pair Y E)))) H A B)"
			'(yc_sync_last (yc_kind_of ym_read_set) (yc_kind_of ym_read_set) (yc_loc_of ym_read_set hl) (yc_loc_of ym_read_set hl)
				(yc_val_of ym_read_set hl ho hy he)))
		(theorem F yc_sync_same ((M W N A class) (a #"yc_kind A = kind_read"))
			#"yc_loc A = ym_io ∨ yc_loc A = ym_space → yc_sync M W N A A"
			'(Lsyl (ax_mp (iani (iani a a) mEqId) yc_sync_of) (orrd (iand Lid (La1i mEqId)))))
		(theorem F yc_sync_special ((M W N L O Y E D Q C class) (hl #"is_set L"))
			#"L = ym_io ∨ L = ym_space → yc_sync M W N (ym_action (pair kind_read (pair L (pair O (pair Y E)))) D Q C) (ym_action (pair kind_read (pair L (pair O (pair Y E)))) D Q C)"
			(proof
				(l #"yc_loc (ym_action (pair kind_read (pair L (pair O (pair Y E)))) D Q C) = L" (yc_loc_of ym_read_set hl))
				(Lsyl (yc_sync_same (yc_kind_of ym_read_set)) (bi2i (oreqi (ax_mp l Teqeq1) (ax_mp l Teqeq1))))))
		(theorem F yc_write_not_read ((L O X E D Q C class))
			#"¬ yc_kind (ym_action (pair kind_write (pair L (pair O (pair X E)))) D Q C) = kind_read"
			(proof
				(k #"yc_kind (ym_action (pair kind_write (pair L (pair O (pair X E)))) D Q C) = kind_write" (yc_kind_of ym_write_set))
				(ax_mp (ax_mp kinds_differ anll) (ax_mp (mpi k Teqtr3) con3))))
		(theorem F yc_fence_not_read ((O D Q C class)) #"¬ yc_kind (ym_action (ym_label_fence O) D Q C) = kind_read"
			(proof
				(k #"yc_kind (ym_action (pair kind_fence (pair mz (pair O (pair mz excl_no)))) D Q C) = kind_fence" (yc_kind_of ym_fence_set))
				(ax_mp (ax_mp kinds_differ anlr) (ax_mp (mpi k Teqtr3) con3))))
	))
