# The per-run premises of sxc_bk_e2e (work/SX/cmd/bke2e.mm0) at the backend input that yair.scm wrote: writes into
# DIR claim.mm0 (the evaluator's facts and equations at the literal blocks and data, as `ya-prove sx` states them,
# then theorem sxy_premises: sxc_bkPrem L D) and proof.scm, its proof by (SX eval eval) and bke2e's sxc_bkJ0,
# sxc_bkT0, sxc_bkH0 and sxc_bkH1. Untrusted: mm0-c judges the claim.
# Usage: ya-elab -I work work/SX/cmd/bkprem.scm TERM.in DIR WORK
# Exit 0 written; 1 no such proof here: block 0 takes entry values, there are tables or more than 1 heap; 2 bad
# usage; 3 TERM.in not 2 values, or DIR not written
(import (owl toplevel) (ya sys) (only (SX lisp sx) sx-mangle))

(define (text x) (cond ((string? x) x) ((symbol? x) (symbol->string x)) ((number? x) (number->string x 10)) (else (str x))))

# a datum of TERM.in → the evaluator's term: numerals as Nats, nullary constructors as (sx_C); #false if none
(define (term d)
	(define (ctor s) (string->symbol (string-append "sx_" (symbol->string (sx-mangle s)))))
	(cond
		((and (integer? d) (= d 0)) '(sx_Z))
		((and (integer? d) (> d 0)) (let ((h (term (quotient d 2)))) (list (if (odd? d) 'sx_B1 'sx_B0) h)))
		((symbol? d) (list (ctor d)))
		((and (pair? d) (list? d) (symbol? (car d)) (pair? (cdr d)))
			(let ((xs (map term (cdr d)))) (and (all (λ (x) x) xs) (cons (ctor (car d)) xs))))
		(else #false)))

# a term as MM0 text, nullary terms bare
(define (mm e)
	(if (null? (cdr e))
		(symbol->string (car e))
		(string-append "(" (symbol->string (car e))
			(string-concatenate (map (λ (x) (string-append " " (mm x))) (cdr e))) ")")))

# the typing rules of the backend's input, tried before auto-options' many others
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

# the length of an (IrList T), #false if not one
(define (irl-length v)
	(cond
		((eq? v 'nil) 0)
		((and (pair? v) (eq? (car v) 'pair) (= (length v) 3)) (let ((n (irl-length (caddr v)))) (and n (+ n 1))))
		(else #false)))

(define (shape? l d)
	(and (or (eq? l 'nil) (and (pair? l) (eq? (car l) 'pair) (= (length l) 3)
				(pair? (cadr l)) (eq? (car (cadr l)) 'block) (= (length (cadr l)) 4) (irl-length (caddr (cadr l)))))
		(pair? d) (eq? (car d) 'data) (= (length d) 3) (irl-length (caddr d))
		(pair? (cadr d)) (eq? (car (cadr d)) 'old) (= (length (cadr d)) 4) (irl-length (list-ref (cadr d) 3))))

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
				(if (not (and (= (length ds) 2) (shape? (car ds) (cadr ds)) (term (car ds)) (term (cadr ds))))
					(err 3 (car args) ": not the blocks and data of a backend run")
					(lets ((l (car ds)) (d (cadr ds))
							# (data (old K P Tb) heaps), block 0 (block CV sig term)
							(heaps (irl-length (caddr d)))
							(k (if (eq? l 'nil) 0 (irl-length (caddr (cadr l)))))
							(tabs (irl-length (list-ref (cadr d) 3))))
						(cond
							((> k 0) (err 1 "block 0 takes " k " entry values: hJ is left open"))
							((> tabs 0) (err 1 tabs " tables: hT is left open"))
							((> heaps 1) (err 1 heaps " heaps: hH is left open"))
							(else
								(lets ((L (term l)) (D (term d)) (Lt (mm L)) (Dt (mm D))
										(old (string-append "(c_p4_old " Dt ")"))
										# (NAME GOAL STATEMENT)
										(goals
											(append
												(list
													(list 'sxy_tyL `(fact (sx_isc_IrList (sxt_c_Block (sxt_c_CodeVal)) ,L))
														(string-append "sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) " Lt))
													(list 'sxy_tyD `(fact (sx_isc_Data (sxt_c_CodeVal) ,D)) (string-append "sx_isc_Data sxt_c_CodeVal " Dt))
													(list 'sxy_k `((c_bk_k ,L (sx_Z)) (sx_Z)) (string-append "c_bk_k " Lt " sx_Z = sx_Z"))
													(list 'sxy_dt `((c_irl_len (c_bk_dt (c_p4_old ,D))) (sx_Z)) (string-append "c_irl_len (c_bk_dt " old ") = sx_Z"))
													(list 'sxy_nh `((c_p4_nh ,D) ,(term heaps)) (string-append "c_p4_nh " Dt " = " (mm (term heaps)))))
												(if (= heaps 1)
													(list (list 'sxy_hl `(fact (wceq (list_len (c_p4_hbytes ,D (sx_Z))) (c_p4_hlen ,D (sx_Z))))
														(string-append "list_len (c_p4_hbytes " Dt " sx_Z) = c_p4_hlen " Dt " sx_Z")))
													'())))
										(eval-goals (map (λ (g) (if (eq? (car (cadr g)) 'fact) (list (car g) (cadr g)) (cons (car g) (cadr g)))) goals))
										(all (string-append "sxc_bkPrem " Lt " " Dt))
										(hH (if (= heaps 1) '(ax_mp sxy_hl (ax_mp sxy_nh sxc_bkH1)) '(ax_mp sxy_nh sxc_bkH0)))
										(proof `(iani (iani (iani (iani sxy_tyL sxy_tyD) (ax_mp sxy_k (!! sxc_bkJ0 j))) (ax_mp sxy_dt (!! sxc_bkT0 s t))) ,hH))
										(fs (sys-fs sys))
										(claim
											(string-append "import \"" work "/SX/eval/lemmas.mm0\";\nimport \"" work "/SX/cmd/bke2e.mm0\";\n"
												(string-concatenate
													(map (λ (g) (string-append "theorem " (symbol->string (car g)) ": $ " (caddr g) " $;\n")) goals))
												"theorem sxy_premises: $ " all " $;\n"))
										(proof-scm
											(string-append
												"(import (owl toplevel) (core file) (core main) (only (SX eval eval) sx-eval-goals) (only (sx-cmd chunk) auto-options) "
												"(prefix (only (SX eval lemmas) F) lemmas:) (prefix (only (SX cmd bke2e) F) bke2e:))\n"
												"(define P (proof-file \"claim.mm0\"))\n(import-unit P lemmas:F)\n(import-unit P bke2e:F)\n"
												# sxt_c_Block among the constructors, as a fact's arguments are evaluated
												"(generate P (λ (env param) (sx-eval-goals env 'sxy '" (str eval-goals) "\n"
												"\t(let ((o (auto-options env))) (cons (cons 'ctors (cons 'sxt_c_Block (cdr (assq 'ctors o))))\n"
												"\t\t(cons (cons 'intros (append '" (str intros) " (cdr (assq 'intros o)))) o))))))\n"
												"(theorem P pub sxy_premises () #\"" all "\" '" (str proof) ")\n"
												"(define main (proof-main P))\n")))
									(cond
										((not (write-file-string fs (string-append dir "/claim.mm0") claim)) (err 3 "cannot write " dir "/claim.mm0"))
										((not (write-file-string fs (string-append dir "/proof.scm") proof-scm)) (err 3 "cannot write " dir "/proof.scm"))
										(else 0)))))))))))
