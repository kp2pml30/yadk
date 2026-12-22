# The code of `let X = F` for the ops of constants and of add: the facts that `abp_kOp` takes
(define-library (backend amd64-bootstrap proof sx opkc)
	(import (owl toplevel)
		(core file)
		(mm0 env)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (backend amd64-bootstrap proof sx sym) abs-sym abs-unfolds abs-unfold-name abs-mm0)
		(prefix (only (backend amd64-bootstrap proof sx opkl) F) backend/amd64-bootstrap/proof/sx/opkl:)
		(prefix (only (backend amd64-bootstrap proof sx opkd) F) backend/amd64-bootstrap/proof/sx/opkd:)
		(prefix (only (backend amd64-bootstrap proof sx tyof) F) backend/amd64-bootstrap/proof/sx/tyof:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/opkc"))
		(import-unit F backend/amd64-bootstrap/proof/sx/opkl:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/opkd:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/tyof:F)
		(define (sym-of . parts) (string->symbol (string-concatenate (map (λ (p) (if (symbol? p) (symbol->string p) p)) parts))))
		(define unfolds '(ab_lty))
		(generate F (λ (env mutation) (abs-unfolds env unfolds)))
		(define options
			(list
				'(intros sx_Z_set sx_B0_set sx_B1_set sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el ws_prSet)
				(cons 'rules (cons 'ws_fstPr (cons 'ws_sndPr (map abs-unfold-name unfolds))))
				'(equations)
				'(congs sx_indCong)
				'(ctors ws_pr)))
		(generate F
			(λ (env mutation)
				(abs-sym env 'abst options
					'((abs_ltConst (B N C E) () (ab_lty B (sx_bConst N C) E))
						(abs_ltAdd (B N Y Z E) () (ab_lty B (sx_bAdd N Y Z) E))
					(abs_ltSub (B N Y Z E) () (ab_lty B (sx_bSub N Y Z) E))
					(abs_ltEq (B Y Z E) () (ab_lty B (sx_bEq Y Z) E))
					(abs_ltLtu (B Y Z E) () (ab_lty B (sx_bLtu Y Z) E))
					(abs_ltAddr (B L E) () (ab_lty B (sx_bAddr L) E))))))
		(define refl '(La1i mEqId))
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(define (exps n p) (if (<= n 1) p `(exp ,(exps (- n 1) p))))
		(define (mp* f . ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl f (car ps)) (cdr ps)))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (all-h k0 k1 n) (map (λ (k) (h k n)) (iota k0 1 (+ k1 1))))
		# the decoded op, the value type and the number of octets from their lemmas
		(define (ty-eq lt-lem tyBv) (tr `(Lsyl abs_tyCg2 (La1i ,lt-lem)) tyBv))
		(theorem F pub abs_opKConst ((B W J X N C E L R class))
			#"sx_isNat X -> paLT (natv X) u1000 -> sx_isNat N -> sx_isNat C -> paLT (natv C) word_mod64 -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> pNat J ->
abs_win W J mz (ab_puts (ab_op X (sx_bConst N C)) L R) ->
abp_kOp (sxd_prog B) (abs_Lof B) W (x_addr J) (natv X) (sxd_op (sx_bConst N C)) (abs_tyOf E) (natv (ab_len (ab_op X (sx_bConst N C)))) (sxd_ty (ab_lty B (sx_bConst N C) E))"
			(lets ((n 10) (g (λ (k) (h k n)))
					(row (apply mp* (cons 'abs_constK (all-h 1 10 n)))))
				(exps n (mp* 'abs_kopConst '(La1i sxd_natvSet) '(La1i sxd_natvSet) '(La1i sxd_opConst) (mp* 'abs_dConst (g 1) (g 4))
					(ty-eq 'abs_ltConst `(Lsyl sxd_tyBv ,(g 3))) `(Lsyl anl ,row) `(Lsyl anr ,row)))))))
