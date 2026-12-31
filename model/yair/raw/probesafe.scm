(define-library (model yair raw probesafe)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw fits) F) model/yair/raw/fits:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probesafe"))
		(import-unit F model/yair/raw/fits:F)
		(def F local yc_safe ((P class) (l set) (M class) (t b set)) wff
			#"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) M")
		(theorem F yc_safe_of ((P M class) (l t b set))
			#"ym_wf P (adjoin_class empty_class (pair t b)) M ∧ yb_layout P l ∧ ¬ ym_ub P (adjoin_class empty_class (pair t b)) M → yc_safe P l M t b" 'Lid)
		(theorem F yc_safe_wf ((P M class) (l t b set))
			#"yc_safe P l M t b → ym_wf P (adjoin_class empty_class (pair t b)) M" 'anll)
		(theorem F yc_safe_layout ((P M class) (l t b set)) #"yc_safe P l M t b → yb_layout P l" 'anlr)
		(theorem F yc_safe_no_ub ((P M class) (l t b set))
			#"yc_safe P l M t b → ¬ ym_ub P (adjoin_class empty_class (pair t b)) M" 'anr)
		(def F local yc_bad_access ((P T M class) (l g set)) wff
			#"yb_layout P l ∧ ym_runs P l T M g ∧ (raw_reuse g ym_shared ∨ ym_loose g M)")
		(theorem F yc_bad_run ((P T M class) (bound l g set))
			#"∃ l ∃ g yc_bad_access P T M l g → ym_ub P T M"
			(with-dummies (t b s) '(!! eximi l (!! eximi g (iand anl (orld (anwr (eori (orld orr) orr))))))))
		(theorem F yc_reuse_congr ((G H class)) #"G = H → (raw_reuse G ym_shared ↔ raw_reuse H ym_shared)" (proof (by congr)))
		(theorem F yc_loose_congr ((G H M class)) #"G = H → (ym_loose G M ↔ ym_loose H M)" (proof (by congr)))
		(theorem F yc_step_congr ((P L M R S class)) #"L = R ∧ M = S → ym_step P L M = ym_step P R S" (proof (by congr)))
		(theorem F yc_runs_congr ((P T M X Y L G class))
			#"X = L ∧ Y = G → (ym_runs P X T M Y ↔ ym_runs P L T M G)"
			(proof
				(e #"X = L ∧ Y = G → ym_ever Y M = ym_ever G M" (by congr))
				(s #"X = L ∧ Y = G → ym_step P X (ym_ever Y M) = ym_step P L (ym_ever G M)" (Lsyl yc_step_congr (iand anl e)))
				(c #"X = L ∧ Y = G ∧ ym_step P X (ym_ever Y M) = ym_step P L (ym_ever G M) → (ym_runs P X T M Y ↔ ym_runs P L T M G)" (by congr))
				(Lsyl c (iand Lid s))))
		(theorem F yc_bad_move ((P T M class) (l g x y set))
			#"yc_bad_access P T M l g ∧ x = l → y = g → yc_bad_access P T M x y"
			(proof
				(a #"x = l → (yb_layout P x ↔ yb_layout P l)" (by congr))
				(b #"x = l ∧ y = g → (ym_runs P x T M y ↔ ym_runs P l T M g)" yc_runs_congr)
				(c #"y = g → (raw_reuse y ym_shared ↔ raw_reuse g ym_shared)" yc_reuse_congr)
				(d #"y = g → (ym_loose y M ↔ ym_loose g M)" yc_loose_congr)
				(by taut a b c d (yc_bad_access P T M l g) (yc_bad_access P T M x y))))
		(theorem F yc_ub_access ((P T M class) (l g set))
			#"yb_layout P l ∧ ym_runs P l T M g ∧ (raw_reuse g ym_shared ∨ ym_loose g M) → ym_ub P T M"
			(proof
				(h #"yc_bad_access P T M l g ∧ x = l → ∃ y yc_bad_access P T M x y" (Lmpd (La1i set_is_set) (!! eximd y yc_bad_move)))
				(e #"yc_bad_access P T M l g → ∃ x ∃ y yc_bad_access P T M x y" (Lmpd (La1i set_is_set) (!! eximd x (exp h))))
				(Lsyl (!! yc_bad_run x y) e)))
		# Each graph we build for this layout has safe accesses
		(theorem F yc_safe_run ((P M class) (l t b g set))
			#"yc_safe P l M t b → ym_runs P l (adjoin_class empty_class (pair t b)) M g → ¬ raw_reuse g ym_shared ∧ ¬ ym_loose g M"
			(proof
				(y #"yc_safe P l M t b → yb_layout P l" yc_safe_layout)
				(n #"yc_safe P l M t b → ¬ ym_ub P (adjoin_class empty_class (pair t b)) M" yc_safe_no_ub)
				(u #"yb_layout P l ∧ ym_runs P l (adjoin_class empty_class (pair t b)) M g ∧ (raw_reuse g ym_shared ∨ ym_loose g M) → ym_ub P (adjoin_class empty_class (pair t b)) M" yc_ub_access)
				(by taut y n u)))
	))
