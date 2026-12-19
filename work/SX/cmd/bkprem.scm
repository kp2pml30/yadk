# The per-run premises of sxc_bk_e2e (work/SX/cmd/bke2e.mm0) at the backend input that yair.scm wrote: writes into
# DIR claim.mm0 (theorem sxy_premises: hL /\ hD /\ hJ /\ hT /\ hH at the literal blocks and data, as `ya-prove sx`
# states them, after the evaluator's facts and equations it rests on) and proof.scm, its proof by (SX eval eval) and
# bke2e's sxc_bkJ0, sxc_bkT0, sxc_bkH0 and sxc_bkH1. Untrusted: mm0-c judges the claim.
# Usage: ya-elab -I work work/SX/cmd/bkprem.scm TERM.in DIR WORK
# Exit 0 written; 1 no such proof here: block 0 takes entry values or there are tables (hJ, hT then stay open),
# or more than 1 heap; 2 bad usage
(import (owl toplevel) (ya sys) (only (SX lisp sx) sx-mangle))

(define (text x) (cond ((string? x) x) ((symbol? x) (symbol->string x)) ((number? x) (number->string x 10)) (else (str x))))

# a datum of TERM.in → the evaluator's term: numerals as Nats, nullary constructors as (sx_C)
(define (term d)
	(cond
		((and (integer? d) (= d 0)) '(sx_Z))
		((integer? d) (list (if (odd? d) 'sx_B1 'sx_B0) (term (quotient d 2))))
		((symbol? d) (list (string->symbol (string-append "sx_" (symbol->string (sx-mangle d))))))
		(else (cons (car (term (car d))) (map term (cdr d))))))

# a term as MM0 text, nullary terms bare
(define (mm e)
	(if (null? (cdr e))
		(symbol->string (car e))
		(string-append "(" (symbol->string (car e))
			(string-concatenate (map (λ (x) (string-append " " (mm x))) (cdr e))) ")")))

(define intros
	'(sx_isc_Data_data sx_isc_Old_old sx_isc_Tab_tab sx_isc_Heap_heap sx_isc_IrList_pair sx_isc_IrList_nil
		sx_isc_Block_block sx_isc_Term_op sx_isc_Term_eff sx_isc_Term_br sx_isc_Term_jmp sx_isc_Term_exit
		sx_isc_Op_fConst1 sx_isc_Op_fConst64 sx_isc_Op_fEq64 sx_isc_Op_fAdd64 sx_isc_Op_fSub64 sx_isc_Op_fZext8 sx_isc_Op_fLoad8
		sx_isc_Op_fGet sx_isc_Op_fAddr sx_isc_Op_fMem sx_isc_Op_fTable sx_isc_Op_fLtU64 sx_isc_Op_fTrunc8 sx_isc_Op_fShr32
		sx_isc_Op_fShl32 sx_isc_Eff_eStore8 sx_isc_Eff_eSet sx_isc_Ty_tWord sx_isc_Ty_tCode sx_isc_Ty_tMem sx_isc_Ty_tTable
		sx_isc_Width_w1 sx_isc_Width_w8 sx_isc_Width_w64 sx_isc_Idx_cz sx_isc_Idx_s sx_isc_CodeVal_vHelper
		sx_isc_Val_wordV sx_isc_Val_codeV sx_isc_Val_handleV sx_isList_Cons sx_isList_Nil sx_isNat_Z sx_isNat_B0 sx_isNat_B1
		sx_isc_IrList_el sx_isc_Block_el sx_isc_Ty_el sx_isc_Tab_el sx_isc_Heap_el sx_isc_Val_el sx_isc_CodeVal_el
		sx_isNat_el))

(define (irl-length v) (if (eq? v 'nil) 0 (+ 1 (irl-length (caddr v)))))

(define (main sys)
	(define (err code . parts)
		(write-stderr sys (string-append "bkprem: " (string-concatenate (map text parts)) "\n"))
		code)
	(lets ((args (cdr (command-line sys))))
		(if (not (= (length args) 3))
			(err 2 "usage: bkprem.scm TERM.in DIR WORK")
			(lets ((src (read-file-string (sys-fs sys) (car args)))
					(ds (if src (force-ll (read-ll src)) '()))
					(dir (cadr args)) (work (caddr args)))
				(if (not (= (length ds) 2))
					(err 2 (car args) ": not 2 datums")
					(lets ((l (car ds)) (d (cadr ds))
							# (data (old K P Tb) heaps), block 0 (block CV sig term)
							(old (cadr d)) (heaps (irl-length (caddr d)))
							(k (if (eq? l 'nil) 0 (irl-length (caddr (cadr l)))))
							(tabs (irl-length (list-ref old 3))))
						(cond
							((> k 0) (err 1 "block 0 takes " k " entry values: hJ is left open"))
							((> tabs 0) (err 1 tabs " tables: hT is left open"))
							((> heaps 1) (err 1 heaps " heaps"))
							(else
								(lets ((L (term l)) (D (term d)) (Lt (mm L)) (Dt (mm D))
										(goals
											(append
												`((sxy_tyL (fact (sx_isc_IrList (sxt_c_Block (sxt_c_CodeVal)) ,L)))
													(sxy_tyD (fact (sx_isc_Data (sxt_c_CodeVal) ,D)))
													(sxy_k (c_bk_k ,L (sx_Z)) (sx_Z))
													(sxy_dt (c_irl_len (c_bk_dt (c_p4_old ,D))) (sx_Z))
													(sxy_nh (c_p4_nh ,D) ,(term heaps)))
												(if (= heaps 1) `((sxy_hl (fact (wceq (list_len (c_p4_hbytes ,D (sx_Z))) (c_p4_hlen ,D (sx_Z)))))) '())))
										(sub (λ (s) (string-append "(" s ")")))
										(old (string-append "(c_p4_old " Dt ")"))
										(row (string-append "(c_irl_nth_or (c_bk_dt " old ") s sx_Z)"))
										(stmts
											(append
												(list
													(string-append "sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) " Lt)
													(string-append "sx_isc_Data sxt_c_CodeVal " Dt)
													(string-append "c_bk_k " Lt " sx_Z = sx_Z")
													(string-append "c_irl_len (c_bk_dt " old ") = sx_Z")
													(string-append "c_p4_nh " Dt " = " (mm (term heaps))))
												(if (= heaps 1)
													(list (string-append "list_len (c_p4_hbytes " Dt " sx_Z) = c_p4_hlen " Dt " sx_Z"))
													'())))
										(hJ (string-append "A. j (sx_isNat j -> paLT (natv j) (natv (c_bk_k " Lt " sx_Z)) -> paLT (natv j) (natv (c_irl_len (c_bk_dp " old "))) /\\ "
											"sxbv_kd (c_irl_nth_or (c_bk_sig " Lt " sx_Z) j (sx_tWord sx_w1)) (c_irl_nth_or (c_bk_dp " old ") j (sx_wordV sx_Z)))"))
										(hT (string-append "A. s (sx_isNat s -> A. t (sx_isNat t -> paLT (natv s) (natv (c_irl_len (c_bk_dt " old "))) -> "
											"paLT (natv t) (natv (c_bk_ncell " old ")) -> paLT (natv t) (natv (c_irl_len (sx_arg3 " row "))) /\\ "
											"sxbv_kd (sx_arg2 " row ") (c_irl_nth_or (sx_arg3 " row ") t (sx_wordV sx_Z))))"))
										(all (string-append (sub (string-append (sub (string-append (sub (string-append (sub (car stmts)) " /\\ " (sub (cadr stmts))))
											" /\\ " (sub hJ))) " /\\ " (sub hT))) " /\\ sxpb_hOk " Dt))
										(hH (if (= heaps 1) '(ax_mp sxy_hl (ax_mp sxy_nh (!! sxc_bkH1 k))) '(ax_mp sxy_nh (!! sxc_bkH0 k))))
										(proof `(iani (iani (iani (iani sxy_tyL sxy_tyD) (ax_mp sxy_k (!! sxc_bkJ0 j))) (ax_mp sxy_dt (!! sxc_bkT0 s t))) ,hH))
										(fs (sys-fs sys))
										(claim
											(string-append "import \"" work "/SX/eval/lemmas.mm0\";\nimport \"" work "/SX/cmd/bke2e.mm0\";\n"
												(string-concatenate
													(map (λ (gs) (string-append "theorem " (symbol->string (car (car gs))) ": $ " (cdr gs) " $;\n")) (zip cons goals stmts)))
												"theorem sxy_premises {j s t: set}: $ " all " $;\n"))
										(proof-scm
											(string-append
												"(import (owl toplevel) (core file) (core main) (only (SX eval eval) sx-eval-goals) (only (sx-cmd chunk) auto-options) "
												"(prefix (only (SX eval lemmas) F) lemmas:) (prefix (only (SX cmd bke2e) F) bke2e:))\n"
												"(define P (proof-file \"claim.mm0\"))\n(import-unit P lemmas:F)\n(import-unit P bke2e:F)\n"
																								# the type sxt_c_Block sxt_c_CodeVal a value, as its arguments are evaluated; the typing
												# rules first, as the backtracking tries them in order
												"(generate P (λ (env param) (sx-eval-goals env 'sxy '" (str goals) "\n"
												"\t(let ((o (auto-options env))) (cons (cons 'ctors (cons 'sxt_c_Block (cdr (assq 'ctors o))))\n"
												"\t\t(cons (cons 'intros (append '" (str intros) " (cdr (assq 'intros o)))) o))))))\n"
												"(theorem P pub sxy_premises ((bound j s t set)) #\"" all "\" '" (str proof) ")\n"
												"(define main (proof-main P))\n")))
									(cond
										((not (write-file-string fs (string-append dir "/claim.mm0") claim)) (err 1 "cannot write " dir "/claim.mm0"))
										((not (write-file-string fs (string-append dir "/proof.scm") proof-scm)) (err 1 "cannot write " dir "/proof.scm"))
										(else 0)))))))))))
