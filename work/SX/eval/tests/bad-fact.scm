# A control: a fact goal that is false, sx_B0 sx_Z being no natural
(define-library (SX eval tests bad-fact)
	(import (owl toplevel)
		(core file)
		(only (SX eval eval) sx-eval-goals)
		(prefix (only (SX eval lemmas) F) SX/eval/lemmas:))
	(export F)
	(begin
		(define F (unit "SX/eval/tests/bad-fact"))
		(import-unit F SX/eval/lemmas:F)
		(generate F
			(λ (env mutation)
				(sx-eval-goals env 'evt '((ty_bad (fact (sx_isNat (sx_B0 (sx_Z)))))) '((intros sx_isNat_Z sx_isNat_B0 sx_isNat_B1)))))))
