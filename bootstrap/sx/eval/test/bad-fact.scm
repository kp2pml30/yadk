# A control: a fact goal that is false, sx_B0 sx_Z being no natural
(define-library (bootstrap sx eval test bad-fact)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/eval/test/bad-fact"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(generate F
			(λ (env mutation)
				(sx-eval-goals env 'evt '((ty_bad (fact (sx_isNat (sx_B0 (sx_Z)))))) '((intros sx_isNat_Z sx_isNat_B0 sx_isNat_B1)))))))
