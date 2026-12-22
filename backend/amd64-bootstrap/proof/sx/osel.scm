# Selections whose nat_lt stays a condition, for deduction form
(define-library (backend amd64-bootstrap proof sx osel)
	(import (owl toplevel)
		(core file)
		(mm0 env)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (backend amd64-bootstrap proof sx sym) abs-sym abs-unfolds abs-unfold-name abs-mm0)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (backend amd64-bootstrap proof sx sel) F) backend/amd64-bootstrap/proof/sx/sel:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/osel"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/sel:F)
		(define (num n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (num (quotient n 2)))))
		# nat_lt kept a call, which the hypotheses decide
		(define unfolds '(ab_cell ab_raw ab_get ab_put ab_push ab_pop ab_shift ab_mask ab_alu ab_cmp ab_shl ab_sys ab_ret ab_branch))
		(generate F (λ (env mutation) (abs-unfolds env (filter (λ (u) (not (env-thm env (abs-unfold-name u)))) (cons (quote nat_lt) unfolds)))))
		(define (sym . parts) (string->symbol (string-concatenate (map (λ (p) (if (symbol? p) (symbol->string p) p)) parts))))
		(define fns '("ab_moves" "nat_shr" "nat_low" "nat_pred" "nat_subb" "list_append" "list_len" "nat_inc" "nat_add" "nat_cmp" "nat_eq"))
		(define options
			(list
				(cons 'intros
					(append '(sx_Z_set sx_B0_set sx_B1_set sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el ws_prSet)
						(map (λ (f) (sym f "__rc_set")) fns) (map (λ (f) (sym f "__rc_stepSet")) fns)))
				(cons 'rules (append '(ws_fstPr ws_sndPr) (map abs-unfold-name unfolds) (map (λ (f) (sym f "__rc_app")) fns)))
				(cons 'equations (list (abs-unfold-name 'nat_lt)))
				(cons 'congs (append '(sx_indCong) (map (λ (f) (sym f "__rcEq")) fns)))
				'(ctors ws_pr)))
		(define (lt h x n b) (list h (list 'nat_lt x (num n)) (if b '(sx_True) '(sx_False))))
		(define (op name vars f) (list (string->symbol (string-append "abs_osel" name)) (cons 'X vars) '() `(ab_op X ,f)))
		(define goals
			(list
				(op "Add" '(N Y Z) '(sx_bAdd N Y Z))
				(op "Sub" '(N Y Z) '(sx_bSub N Y Z))
				(op "Trunc" '(N Y) '(sx_bTrunc N Y))
				(op "Shl" '(N K Y) '(sx_bShl N K Y))
				(op "Lshr" '(K Y) '(sx_bLshr K Y))))
		(generate F (λ (env mutation) (map (λ (d) (if (eq? (car d) 'pub) (cons 'local (cdr d)) d)) (abs-sym env 'absv options goals))))))
