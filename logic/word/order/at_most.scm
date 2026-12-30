(define-library (logic word order at_most)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic word order order) F) logic/word/order/order:)
		(prefix (only (logic relation tactic) F) logic/relation/tactic:))
	(export F)
	(begin
		(define F (unit "logic/word/order/at_most"))
		(import-unit F logic/word/order/order:F)
		(import-unit F logic/relation/tactic:F)
		(def F paLE ((A B class)) wff #"A = B ∨ paLT A B")
		(infixl F paLE #"≤" 50)
		(theorem F pub pNat_is_set ((A class)) #"pNat A → is_set A" '(!! eximi n anr))
		(theorem F pub le_refl ((A class)) #"A ≤ A"
			(proof (e #"A = A" mEqId) (by taut (paLE A A) e)))
		(theorem F pub le_of_lt ((A B class)) #"paLT A B → A ≤ B" (proof (by taut (paLE A B))))
		(theorem F pub le_lt_trans ((A B C class)) #"pNat A → A ≤ B → paLT B C → paLT A C"
			(proof
				(t #"pNat A → paLT A B → paLT B C → paLT A C" ordTrans)
				(c #"A = B → (paLT A C ↔ paLT B C)" (by congr))
				(by taut (paLE A B) t c)))
		(theorem F pub lt_le_trans ((A B C class)) #"pNat A → paLT A B → B ≤ C → paLT A C"
			(proof
				(t #"pNat A → paLT A B → paLT B C → paLT A C" ordTrans)
				(c #"B = C → (paLT A B ↔ paLT A C)" ordLtCongR)
				(by taut (paLE B C) t c)))
		(theorem F pub le_trans ((A B C class)) #"pNat A → A ≤ B → B ≤ C → A ≤ C"
			(proof
				(t #"pNat A → A ≤ B → paLT B C → paLT A C" le_lt_trans)
				(c #"B = C → (A ≤ B ↔ A ≤ C)" (by congr))
				(by taut (paLE B C) (paLE A C) t c)))
		(theorem F pub le_not_lt ((A B class)) #"pNat A → A ≤ B → ¬ paLT B A"
			(proof
				(t #"pNat A → A ≤ B → paLT B A → paLT A A" le_lt_trans)
				(i #"pNat A → ¬ paLT A A" ordIrrefl)
				(by taut t i)))
		(theorem F pub le_antisym ((A B class)) #"pNat A → A ≤ B → B ≤ A → A = B"
			(proof
				(n #"pNat A → A ≤ B → ¬ paLT B A" le_not_lt)
				(s #"B = A → A = B" (opsSym Lid))
				(by taut (paLE B A) n s)))))
