# The pushing of 1 small text, by the evaluator, and the program of the dialect that its output is
(define-library (frontend lisp push correct-example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (mm0 env) env-names)
		(only (bootstrap sx eval eval) sx-eval-start sx-eval sx-eval-tree sx-eval-goals)
		(only (bootstrap sx-compiler decode bridge) sxb-lit)
		(only (frontend sx text terms) sym tr)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (frontend lisp push correct) F) frontend/lisp/push/correct:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/correct-example"))
		(import-unit F frontend/lisp/push/correct:F)
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(define text (string->list "(define main (lambda (sys) 0))"))
		(def F lph_main () class (foldr (λ (c rest) (str "sx_Cons (" (sxb-lit c) ") (" rest ")")) "sx_Nil" text))

		# the bodies of the blocks 0, 1, 2, 4
		(def F local lphArgs () class "sxd_from1 (sxd_cons mz (sxd_cons u1 (sxd_cons u2 (sxd_cons (Tb1 u1) mz))))")
		(def F local lphLams () class "sxd_cons (pr u1 u2) mz")
		(def F local lphJ0 () class
			"yb_let u2 (ll_closure u1 u1 mz) (yb_let (Tb1 u1) (ll_rec lphLams mz) (yb_let u4 (ll_var (Tb1 u1) mz mz) (ll_apply u2 (pr u4 mz) u1)))")
		(def F local lphJ1 () class (str "yb_let u2 (ll_const (lm_prim lp_exit)) (yb_let (Tb1 u1) (ll_var mz u1 mz) (yb_let u4 (ll_frame u4 lphArgs) "
			"(yb_let (Tb1 u2) (ll_var mz mz mz) (yb_let (Tb0 (Tb1 u1)) (ll_var mz u1 mz) (ll_apply (Tb1 u2) (pr (Tb0 (Tb1 u1)) mz) u4)))))"))
		(def F local lphJ2 () class "yb_let u2 (ll_const (lp_nat mz)) (ll_return u1 u2)")
		(def F local lphJ4 () class "ll_apply (Tb1 u1) (pr u4 (pr mz mz)) u2")
		(def F local lphRest () class "sxd_cons ll_value (sxd_cons ll_env (sxd_cons ll_cont (sxd_cons ll_value (sxd_cons ll_value mz))))")
		(def F local lphP () class (str "lt_add (lt_add (lt_add (lt_add mz (pr u2 (pr lpd_body lphJ2))) (pr u4 (pr lphRest lphJ4))) "
			"(pr u1 (pr lpd_body lphJ1))) (pr mz (pr lpd_body lphJ0))"))

		(theorem F lphAddC ((A B C D class)) #"A = C -> B = D -> lt_add A B = lt_add C D" '(exp lnAddC))
		(theorem F lphPrC ((A B C D class)) #"A = C -> B = D -> pr A B = pr C D" 'xPairEq)
		(define (num n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (num (quotient n 2)))))
		(define octets (foldr (λ (c rest) (list 'sx_Cons (num c) rest)) '(sx_Nil) text))
		(define (ends? s p)
			(let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s (- n m) n) p))))
		(define (starts? s p)
			(let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s 0 m) p))))
		(define ops '(Const Var Closure Rec Frame))
		(define terms '(Let Apply Return))
		(define (named pre xs) (map (λ (x) (string->symbol (str pre x))) xs))
		# the lemmas that the export made, and the equations of dec.mm0
		(define (options env)
			(let* ((names (map symbol->string (caddr (env-names env))))
					(of (λ (p) (map string->symbol (filter (λ (s) (or (starts? s "sx_") (starts? s "lps_") (starts? s "list_") (starts? s "nat_"))) (filter p names)))))
					(pick (λ (end) (of (λ (s) (ends? s end))))))
				(list
					(cons 'intros (append '(ws_prSet sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el sx_isList_Nil sx_isList_Cons sx_isLBlock_el sx_isLLam_el
							sx_isLBlock_lbBody sx_isLBlock_lbRest sx_isLLam_lLam sx_isLConst_lvPrim sx_isLConst_lvDatum sx_isLDatum_ldInt)
						(named "sx_isLOp_lo" ops) (named "sx_isLTerm_lt" terms) (pick "_set") (pick "__rc_stepSet")))
					(cons 'rules (append '(ws_fstPr ws_sndPr lpd_progNil lpd_progCons lpd_blockBody lpd_blockRest lpd_constDatum lpd_constPrim lpd_datumInt
							lpd_lamsNil lpd_lamsCons lpd_listNil lpd_listCons lpd_valuesNil lpd_valuesCons sxd_natsNil sxd_natsCons natv_Z natv_B0 natv_B1)
						(named "lpd_op" ops) (named "lpd_term" terms) (pick "__rc_app")))
					(cons 'congs (append '(sx_indCong rec_appEqA sxb_spEq sxb_trEq natvEq sxd_consEq sxd_from1Eq lphAddC lphPrC Tb0eq Tb1eq) (pick "__rcEq")))
					'(by-value lpd_prog lpd_block lpd_term lpd_op lpd_const lpd_datum lpd_lams lpd_list lpd_values sxd_nats natv)
					'(ctors ws_pr pr Tb0 Tb1 lt_add sxd_cons sxd_from1 yb_let ll_const ll_var ll_closure ll_rec ll_frame ll_apply ll_return lm_prim lp_nat))))
		(generate F
			(λ (env mutation)
				(lets ((o (options env)) (v p st (sx-eval (sx-eval-start env 'lphv o) (list 'lps_text octets))) (t (sx-eval-tree st v)))
					(map (λ (d) (cons 'local (cdr d)))
						(sx-eval-goals env 'lphv
							`((lphVal (lps_text ,octets) ,t) (lphValSet (fact (ws_isSet ,(cadr t)))) (lphProg (lpd_prog ,(cadr t)))) o)))))
		(theorem F lphProgIs ((Q class)) #"lps_text lph_main = sx_Some Q -> lpd_prog Q = lphP"
			(tr `(Lsyl sxb_spEq (Lsyl sx_Some_inj1 ,(tr (sym 'Lid) '(La1i lphVal)))) '(La1i lphProg)))
		(theorem F lphSomeOf ((B W class) (bound o set) (hs #"xSet W") (e #"B = sx_Some W")) #"T. -> E. o B = sx_Some o"
			'(!! xPut o hs (mEqTrd (La1i e) (Lsyl sx_Some_eq (Lsyl Teqcom anr)))))
		(theorem F pub lph_example ((bound q set)) #"E. q lps_text lph_main = sx_Some q" '(ax_mp tru (!! lphSomeOf q lphValSet lphVal)))))
