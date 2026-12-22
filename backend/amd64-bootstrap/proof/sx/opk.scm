# The op layer of a let and of a do: the code of every form of op in the window of its site
(define-library (backend amd64-bootstrap proof sx opk)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64-bootstrap proof sx opki) F) backend/amd64-bootstrap/proof/sx/opki:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/opk"))
		(import-unit F backend/amd64-bootstrap/proof/sx/opki:F)
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(define (exps n p) (if (<= n 1) p `(exp ,(exps (- n 1) p))))
		(define (mp* f . ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl f (car ps)) (cdr ps)))
		(define (gens vars p) (if (null? vars) p `(!! ax_gen ,(car vars) ,(gens (cdr vars) p))))
		(theorem F pub abs_opKAll ((bound b w j x f g t l r n v s y wv sv d1 d2 d3 d4 d5 d6 d7 p q o1 o2 o3 set))
			#"A. b A. w A. j A. x A. f A. g A. t A. l A. r (sx_isList sxt_BBlock b -> sx_isNat x -> paLT (natv x) u1000 -> sx_isBOp f -> sx_isList sxt_Bind g -> ab_fits_op f (list_len b) g = sx_True -> sx_isList sxt_TBind t -> (A. y (sx_isNat y -> paLT mz (natv (ab_width g y)) -> (ab_has t y = sx_True /\ ab_tlook t y = sx_bBv (ab_width g y)))) -> sx_isLabels l -> abs_lb l -> sx_isList abs_byte r -> pNat j -> abs_win w j mz (ab_puts (ab_op x f) l r) -> (A. n A. v ((sx_isNat n /\ pr (natv n) v e. abs_Lof b) -> E. s ((sx_isNat s /\ paLT (natv s) u100000000) /\ (ab_quad_at l n = ab_quad s /\ natv s = v)))) -> abp_kOp (sxd_prog b) (abs_Lof b) w (x_addr j) (natv x) (sxd_op f) (abs_tyOf t) (natv (ab_len (ab_op x f))) (sxd_ty (ab_lty b f t)))"
			(gens '(b w j x f g t l r)
				(exps 14 (apply mp* (cons '(!! abs_oiAll n v s y wv sv d1 d2 d3 d4 d5 d6 d7 p q o1 o2 o3) (map (λ (k) (h k 14)) '(4 1 2 3 5 6 7 8 9 10 11 12 13 14)))))))
	))
