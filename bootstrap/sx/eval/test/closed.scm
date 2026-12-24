# A case lemma whose shape is closed, `sx_B1 sx_Z`: what it assumes of that is not remembered for the next lemma
(define-library (bootstrap sx eval test closed)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/eval/test/closed"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(def F shut ((X class)) class #"ws_if (sx_head (sx_arg1 X) = sym_Z) sx_Z X")
		(theorem F pub shut_eq ((X class)) #"ws_isSet X -> shut X = ws_if (sx_head (sx_arg1 X) = sym_Z) sx_Z X" '(La1i mEqId))
		(def F shut2 ((X Y class)) class #"ws_if (sx_head (sx_arg1 X) = sym_Z) Y X")
		(theorem F pub shut2_eq ((X Y class)) #"ws_isSet Y -> ws_isSet X -> shut2 X Y = ws_if (sx_head (sx_arg1 X) = sym_Z) Y X"
			'(La1i (La1i mEqId)))
		(generate F
			(λ (env mutation)
				(sx-eval-goals env 'evl
					'((ev_shut (shut (sx_B1 (sx_Z)))) (ev_shut2 (shut2 (sx_B1 (sx_Z)) (sx_B0 (sx_B1 (sx_Z)))))))))))
