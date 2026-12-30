(define-library (model memory tests opt)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory opt object) F) model/memory/opt/object:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/opt"))
		(import-unit F model/memory/opt/object:F)
		(theorem F pub opt_erased ((S T class) (e set)) #"erases S T e → ¬ e ∈ ex_E T"
			(proof
				(k #"erases S T e → (e ∈ ex_E T ↔ e ∈ ex_E S ∧ ¬ e = e)" erases_events)
				(r #"e = e" mEqId)
				(by taut k r)))
		(theorem F pub opt_kept ((S T class) (e a set)) #"erases S T e → a ∈ ex_E T → a ∈ ex_E S"
			(proof
				(k #"erases S T e → (a ∈ ex_E T ↔ a ∈ ex_E S ∧ ¬ a = e)" erases_events)
				(by taut k)))
		(theorem F pub opt_other ((S T class) (e a set)) #"erases S T e → a ∈ ex_E S ∧ ¬ a = e → a ∈ ex_E T"
			(proof
				(k #"erases S T e → (a ∈ ex_E T ↔ a ∈ ex_E S ∧ ¬ a = e)" erases_events)
				(by taut k)))))
