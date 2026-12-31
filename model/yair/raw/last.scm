(define-library (model yair raw last)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw initial) F) model/yair/raw/initial:)
		(prefix (only (model yair raw history) F) model/yair/raw/history:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/last"))
		(import-unit F model/yair/raw/initial:F)
		(import-unit F model/yair/raw/history:F)
		# The last value is the initial one or that of the latest write of L
		(def F local yc_last ((M W I L X class) (dummy j set)) wff
			#"(yc_clear W I L ∧ yc_initial M L X) ∨ ∃ j (yc_latest W I L j ∧ yc_val (value W j) = X)")
		(theorem F yc_last_of_clear ((M W I L X class)) #"yc_clear W I L → yc_initial M L X → yc_last M W I L X"
			(with-dummies (j) '(exp (orld Lid))))
		(theorem F yc_last_of_latest ((M W I L J X class)) #"yc_latest W I L J → yc_val (value W J) = X → yc_last M W I L X"
			(proof
				(n #"yc_latest W I L J → pNat J" (anld (anld yc_latest_data)))
				(c #"j = J → (yc_latest W I L j ∧ yc_val (value W j) = X ↔ yc_latest W I L J ∧ yc_val (value W J) = X)" (by congr))
				(h #"(yc_latest W I L J ∧ yc_val (value W J) = X) ∧ (finiteNat j ∧ j = J) → yc_latest W I L j ∧ yc_val (value W j) = X" (by taut c))
				(exp (!! opsUseNat j (anwl n) (orrd (Lsyl (!! iex j) h))))))
		(theorem F yc_last_elim ((bound j set) (G Q wff) (M W I L X class)
				(a #"G → yc_clear W I L ∧ yc_initial M L X → Q")
				(b #"G → yc_latest W I L j ∧ yc_val (value W j) = X → Q"))
			#"G → yc_last M W I L X → Q" '(eord a (!! opsElim j b)))
		(theorem F yc_last_clear ((M W I L X class)) #"yc_clear W I L → yc_last M W I L X → yc_initial M L X"
			(proof
				(d #"yc_clear W I L → ¬ yc_latest W I L j" yc_clear_not_latest)
				(h #"yc_clear W I L → yc_latest W I L j ∧ yc_val (value W j) = X → yc_initial M L X" (by taut d))
				(!! yc_last_elim j (La1i anr) h)))
		(theorem F yc_last_latest ((M W I L J X class)) #"yc_latest W I L J → yc_last M W I L X → yc_val (value W J) = X"
			(proof
				(d #"yc_clear W I L → ¬ yc_latest W I L J" yc_clear_not_latest)
				(a #"yc_latest W I L J → yc_clear W I L ∧ yc_initial M L X → yc_val (value W J) = X" (by taut d))
				(u #"yc_latest W I L J → yc_latest W I L j → J = j" yc_latest_unique)
				(c #"J = j → (yc_val (value W J) = X ↔ yc_val (value W j) = X)" (by congr))
				(b #"yc_latest W I L J → yc_latest W I L j ∧ yc_val (value W j) = X → yc_val (value W J) = X" (by taut u c))
				(!! yc_last_elim j a b)))
		(theorem F yc_last_one ((M W I L X Y class)) #"yc_last M W I L X → yc_last M W I L Y → X = Y"
			(proof
				(p #"yc_clear W I L → yc_last M W I L X → yc_initial M L X" yc_last_clear)
				(u #"yc_initial M L X → yc_initial M L Y → X = Y" yc_initial_one)
				(a #"yc_last M W I L X → yc_clear W I L ∧ yc_initial M L Y → X = Y" (by taut p u))
				(q #"yc_latest W I L j → yc_last M W I L X → yc_val (value W j) = X" yc_last_latest)
				(e #"yc_val (value W j) = X → yc_val (value W j) = Y → X = Y" Teqtr3)
				(b #"yc_last M W I L X → yc_latest W I L j ∧ yc_val (value W j) = Y → X = Y" (by taut q e))
				(!! yc_last_elim j a b)))
		(theorem F yc_history_last ((M W V I L X class)) #"yc_history W V I → (yc_last M W I L X ↔ yc_last M V I L X)"
			(proof
				(d #"yc_latest W I L j → pNat j ∧ paLT j I" (anld yc_latest_data))
				(l #"yc_history W V I → (yc_latest W I L j ↔ yc_latest V I L j)" yc_history_latest)
				(v #"yc_history W V I → pNat j ∧ paLT j I → value W j = value V j" yc_history_value)
				(c #"value W j = value V j → (yc_val (value W j) = X ↔ yc_val (value V j) = X)" (by congr))
				(b #"yc_history W V I → (yc_latest W I L j ∧ yc_val (value W j) = X ↔ yc_latest V I L j ∧ yc_val (value V j) = X)" (by taut d l v c))
				(oreqd (aneq1d yc_history_clear) (!! exeqd j b))))
		(theorem F yc_gap_last ((M W I H L X class))
			#"pNat I ∧ pNat H ∧ ¬ paLT H I → yc_gap W I H L → (yc_last M W I L X ↔ yc_last M W H L X)"
			'(exp (oreqd (aneq1d (imp yc_gap_clear)) (!! exeqd j (aneq1d (imp yc_gap_latest))))))
		(theorem F yc_last_skip ((M W I L X class)) #"pNat I → ¬ yc_write W I L → (yc_last M W I L X ↔ yc_last M W (ms I) L X)"
			'(exp (Lmpd (imp yc_gap_skip) (Lsyl yc_gap_last (anwl yc_step_bound)))))
		(theorem F yc_last_zero ((M W L X class)) #"yc_last M W mz L X ↔ yc_initial M L X"
			(proof
				(a #"yc_last M W mz L X → yc_initial M L X" (ax_mp yc_clear_zero yc_last_clear))
				(b #"yc_initial M L X → yc_last M W mz L X" (ax_mp yc_clear_zero yc_last_of_clear))
				(by taut a b)))
		(theorem F yc_last_write ((M W I L class)) #"pNat I → yc_write W I L → yc_last M W (ms I) L (yc_val (value W I))"
			(proof
				(a #"pNat I → yc_write W I L → yc_latest W (ms I) L I" yc_latest_write)
				(exp (Lmpd (La1i mEqId) (Lsyl yc_last_of_latest (imp a))))))
	))
