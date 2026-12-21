# Evaluations of the SX pilot's functions as track E exports them (bootstrap sx pilot sqrt)
(define-library (bootstrap sx eval test pilot)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (bootstrap sx pilot sqrt) F) bootstrap/sx/pilot/sqrt:))
	(export F pilot-options)
	(begin
		(define (sym . parts) (string->symbol (string-concatenate (map (λ (p) (if (symbol? p) (symbol->string p) p)) parts))))
		(define fns '("nat_inc" "nat_add" "nat_mul" "nat_cmp" "nat_eq" "isqrt"))
		(define pilot-options
			(list
				(cons 'intros
					(append '(sx_Z_set sx_B0_set sx_B1_set sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el ws_prSet)
						(map (λ (f) (sym f "__rc_set")) fns) (map (λ (f) (sym f "__rc_stepSet")) fns)))
				(cons 'rules (append '(ws_fstPr ws_sndPr) (map (λ (f) (sym f "__rc_app")) fns)))
				(cons 'congs (append '(sx_indCong rec_appEqA) (map (λ (f) (sym f "__rcEq")) fns)))
				'(ctors ws_pr)))

		(define F (unit "bootstrap/sx/eval/test/pilot"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F bootstrap/sx/pilot/sqrt:F)
		(generate F
			(λ (env mutation)
				(sx-eval-goals env 'evp
					'((ev_inc0 (nat_inc (sx_Z)))
						(ev_inc1 (nat_inc (sx_B1 (sx_Z))))
						(ev_inc3 (nat_inc (sx_B1 (sx_B1 (sx_Z)))))
						(ev_add (nat_add (sx_B0 (sx_B1 (sx_Z))) (sx_B1 (sx_B1 (sx_Z)))))
						(ev_mul (nat_mul (sx_B1 (sx_B1 (sx_Z))) (sx_B1 (sx_B1 (sx_Z)))))
						(ev_cmp (nat_cmp (sx_B0 (sx_B1 (sx_Z))) (sx_B1 (sx_B1 (sx_Z)))))
						(ev_eq (nat_eq (sx_B1 (sx_B1 (sx_Z))) (sx_B1 (sx_B1 (sx_Z)))))
						(ev_le (nat_le (sx_B1 (sx_B1 (sx_Z))) (sx_B0 (sx_B1 (sx_Z)))))
						(ev_isqrt (isqrt (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_Z)))))))
						(ev_sqrt (sqrt (sx_B1 (sx_B0 (sx_B0 (sx_B1 (sx_Z)))))))
						(ev_sqrtN (sqrt (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_Z)))))))
						(ev_sqrtZ (sqrt_or_zero (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_Z)))))))))
					(cons (cons 'mutation mutation) pilot-options))))))
