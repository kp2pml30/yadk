# The op `x = y + z` of 64 bits, names 1, 2 and 3, from the backend's selection to the octets of its code
(define-library (backend amd64-bootstrap proof add)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (backend amd64-bootstrap proof export select) F) backend/amd64-bootstrap/proof/export/select:))
	(export F abp-eval)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/add"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F backend/amd64-bootstrap/proof/export/select:F)
		(define (sym . parts) (string->symbol (string-concatenate (map (λ (p) (if (symbol? p) (symbol->string p) p)) parts))))
		(define fns '("ab_puts" "nat_low" "nat_pred" "nat_subb" "nat_shr" "list_append" "list_len" "nat_inc" "nat_add" "nat_cmp" "nat_eq"))
		(define options
			(list
				(cons 'intros
					(append '(sx_Z_set sx_B0_set sx_B1_set sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el ws_prSet)
						(map (λ (f) (sym f "__rc_set")) fns) (map (λ (f) (sym f "__rc_stepSet")) fns)))
				(cons 'rules (append '(ws_fstPr ws_sndPr) (map (λ (f) (sym f "__rc_app")) fns)))
				(cons 'congs (append '(sx_indCong) (map (λ (f) (sym f "__rcEq")) fns)))
				'(ctors ws_pr)))
		(define (num n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (num (quotient n 2)))))
		(define (abp-eval env mutation)
			(sx-eval-goals env 'abpa
				`((abp_addSel (ab_op ,(num 1) (sx_bAdd ,(num 64) ,(num 2) ,(num 3)) (sx_sCell) (sx_Z)))
					(abp_addCode (ab_puts (sx_arg1 (ab_op ,(num 1) (sx_bAdd ,(num 64) ,(num 2) ,(num 3)) (sx_sCell) (sx_Z))) (sx_noLabel) (sx_Nil))))
				(cons (cons 'mutation mutation) options)))
		(generate F abp-eval)))
