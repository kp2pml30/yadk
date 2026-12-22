# The per-run premises of sxc_bk_e2e (cmd/bke2e.mm0) at the backend input that yair.scm wrote: writes into
# DIR claim.mm0 (the defs sxy_L and sxy_D of the literal blocks and data, the evaluator's facts and equations at
# them, as `ya-prove sx` states them, then theorem sxy_premises: sxc_bkPrem L D at the literals) and proof.scm, its
# proof by (bootstrap sx eval eval) and bke2e's lemmas: hJ, hT and hH index by index from the heads of each entry value,
# table cell and their types and from each heap's length. Untrusted: mm0-c judges the claim. The goals name L and D
# by the defs, so the claim grows linearly with them
# Usage: ya-elab -I . cmd/bkprem.scm TERM.in DIR TREE
# Exit 0 written; 1 a premise false: hJ, hT or hH (fewer entry values or cells than used, one not of its kind, more
# than 1 heap or one of more octets than its length) or hS (more entry values or cells than used: bk_dataOk wants
# exact counts); 2 bad usage; 3 TERM.in not the blocks and data, a table not (tab H E CELLS), a heap not (heap H N
# MAX OCTETS), K not below 32 with tables, or DIR not written
(import (owl toplevel) (ya sys) (only (bootstrap sx lang sx) sx-mangle))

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
		sx_isc_Op_fShl32 sx_isc_Op_fLoad64 sx_isc_Eff_eStore8 sx_isc_Eff_eSet sx_isc_Eff_eStore64 sx_isc_Ty_tWord sx_isc_Ty_tCode sx_isc_Ty_tMem sx_isc_Ty_tTable
		sx_isc_Width_w1 sx_isc_Width_w8 sx_isc_Width_w64 sx_isc_Idx_cz sx_isc_Idx_s sx_isc_CodeVal_vHelper
		sx_isc_CodeVal_vCode sx_isc_Code_CCons sx_isc_Code_CNil sx_isc_Instr_C32 sx_isc_Instr_C64 sx_isc_Instr_A32
		sx_isc_Instr_A64 sx_isc_Instr_S32 sx_isc_Instr_S64 sx_isc_Instr_E32 sx_isc_Instr_E64 sx_isc_Instr_Z32 sx_isc_Instr_Z64
		sx_isc_Instr_Get sx_isc_Instr_Set sx_isc_Instr_Block sx_isc_Instr_Loop sx_isc_Instr_Br sx_isc_Instr_BrIf
		sx_isc_Instr_Call sx_isc_Instr_Ret sx_isc_Instr_Load sx_isc_Instr_Store sx_isc_Instr_Size sx_isc_Seq_SCons
		sx_isc_Seq_SNil sx_isc_ValTy_I32 sx_isc_ValTy_I64
		sx_isc_Val_wordV sx_isc_Val_codeV sx_isc_Val_handleV sx_isList_Cons sx_isList_Nil sx_isNat_Z sx_isNat_B0 sx_isNat_B1
		sx_isc_IrList_el sx_isc_Block_el sx_isc_Ty_el sx_isc_Tab_el sx_isc_Heap_el sx_isc_Val_el sx_isc_CodeVal_el
		sx_isc_Code_el sx_isc_Instr_el sx_isc_Seq_el sx_isc_ValTy_el sx_isNat_el))

# a type's head, the head its values have, and bke2e's lemma for the pair
(define kinds '((tWord wordV sxc_kdW) (tCode codeV sxc_kdC) (tTable handleV sxc_kdT) (tMem handleV sxc_kdM)))
(define (head x) (if (pair? x) (car x) x))
(define (sym-of h) (list (string->symbol (string-append "sym_" (symbol->string (sx-mangle h))))))
(define (irl-items v) (if (eq? v 'nil) '() (cons (cadr v) (irl-items (caddr v)))))
(define (name . parts) (string->symbol (string-concatenate (map text parts))))
(define (concat-map f l) (foldr append '() (map f l)))
# the length of a Cons/Nil list, #false if not one
(define (sx-length v)
	(cond
		((eq? v 'Nil) 0)
		((and (list? v) (= (length v) 3) (eq? (car v) 'Cons)) (let ((n (sx-length (caddr v)))) (and n (+ n 1))))
		(else #false)))
(define (heap-ok? h)
	(and (list? h) (= (length h) 5) (eq? (car h) 'heap) (integer? (list-ref h 2)) (>= (list-ref h 2) 0)
		(integer? (list-ref h 3)) (>= (list-ref h 3) 0) (sx-length (list-ref h 4))))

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
		(pair? (cadr d)) (eq? (car (cadr d)) 'old) (= (length (cadr d)) 4) (irl-length (caddr (cadr d)))
		(irl-length (list-ref (cadr d) 3))))

(define (main sys)
	(define (err code . parts)
		(write-stderr sys (string-append "bkprem: " (string-concatenate (map text parts)) "\n"))
		code)
	(lets ((args (cdr (command-line sys))))
		(if (not (= (length args) 3))
			(err 2 "usage: bkprem.scm TERM.in DIR TREE")
			(lets ((src (read-file-string (sys-fs sys) (car args)))
					(ds (if src (force-ll (read-ll src)) '()))
					(dir (cadr args)) (tree (caddr args)))
				(if (not (and (= (length ds) 2) (shape? (car ds) (cadr ds)) (term (car ds)) (term (cadr ds))))
					(err 3 (car args) ": not the blocks and data of a backend run")
					(lets ((l (car ds)) (d (cadr ds))
							# (data (old K P Tb) heaps), block 0 (block CV sig term)
							(heaps (irl-length (caddr d)))
							(sig (if (eq? l 'nil) '() (irl-items (caddr (cadr l)))))
							(old-d (cadr d))
							(dp (irl-items (caddr old-d)))
							(rows (irl-items (list-ref old-d 3)))
							(ncell (if (and (integer? (cadr old-d)) (>= (cadr old-d) 0) (< (cadr old-d) 32)) (expt 2 (cadr old-d)) #false))
							(row-ok? (λ (r) (and (list? r) (= (length r) 4) (eq? (car r) 'tab) (irl-length (list-ref r 3)))))
							(kind (λ (ty v) (let ((k (assq (head ty) kinds))) (and k (eq? (head v) (cadr k)) (caddr k)))))
							(cells (λ (r) (irl-items (list-ref r 3))))
							(cells-ok? (λ (r) (all (λ (c) (kind (caddr r) c)) (take (cells r) ncell)))))
						# more entry values or cells than used leave hJ and hT true but hS false: R3's bk_dataOk takes bk_list, an
						# exact length, of both
						(cond
							((not (all heap-ok? (irl-items (caddr d)))) (err 3 (car args) ": a heap not (heap H N MAX OCTETS)"))
							((> heaps 1) (err 1 "more than 1 heap: hH is false"))
							((not (all (λ (h) (<= (sx-length (list-ref h 4)) (list-ref h 2))) (irl-items (caddr d))))
								(err 1 "a heap of more octets than its length: hH is false"))
							((< (length dp) (length sig))
								(err 1 "block 0 takes " (length sig) " values, the entry gives " (length dp) ": hJ is false"))
							((not (all (λ (n) (kind (list-ref sig n) (list-ref dp n))) (iota 0 1 (length sig))))
								(err 1 "an entry value not of its parameter's kind: hJ is false"))
							((> (length dp) (length sig))
								(err 1 "block 0 takes " (length sig) " values, the entry gives " (length dp) ": hS is false (bk_dataOk wants exact counts)"))
							((not (all row-ok? rows)) (err 3 (car args) ": a table not (tab H E CELLS)"))
							((and (pair? rows) (not ncell)) (err 3 (car args) ": the cells' K not a natural below 32"))
							((any (λ (r) (< (length (cells r)) ncell)) rows) (err 1 "a table of fewer than " ncell " cells: hT is false"))
							((not (all cells-ok? rows)) (err 1 "a table cell not of its table's kind: hT is false"))
							((any (λ (r) (> (length (cells r)) ncell)) rows) (err 1 "a table of more than " ncell " cells: hS is false (bk_dataOk wants exact counts)"))
							(else
								# L and D literal in the defs sxy_L and sxy_D, which every goal but the typing ones names
								(lets ((L* (term l)) (D* (term d)) (Lt (mm L*)) (Dt (mm D*))
										(L '(sxy_L)) (D '(sxy_D)) (Dn "sxy_D")
										(Old `(c_p4_old ,D))
										(k (length sig)) (nt (length rows))
										(row (λ (s) `(c_irl_nth_or (c_bk_dt ,Old) ,(term s) (sx_Z))))
										(top (λ (e) (let ((x (mm e))) (if (null? (cdr e)) x (substring x 1 (- (string-length x) 1))))))
										(eqn (λ (n e v) (list n (list e v) (string-append (top e) " = " (top v)))))
										(nmax (max k nt heaps (if (> nt 0) ncell 0)))
										# (NAME GOAL STATEMENT)
										(goals
											(append
												(list
													(list 'sxy_tyL `(fact (sx_isc_IrList (sxt_c_Block (sxt_c_CodeVal)) ,L*))
														(string-append "sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) " Lt))
													(list 'sxy_tyD `(fact (sx_isc_Data (sxt_c_CodeVal) ,D*)) (string-append "sx_isc_Data sxt_c_CodeVal " Dt))
													(eqn 'sxy_k `(c_bk_k ,L (sx_Z)) (term k))
													(eqn 'sxy_dp `(c_irl_len (c_bk_dp ,Old)) (term k))
													(eqn 'sxy_nt `(c_irl_len (c_bk_dt ,Old)) (term nt))
													(eqn 'sxy_nh `(c_p4_nh ,D) (term heaps)))
												(map
													(λ (n)
														(list (name "sxy_hl" n)
															`(fact (wceq (nat_le (list_len (c_p4_hbytes ,D ,(term n))) (c_p4_hlen ,D ,(term n))) (sx_True)))
															(string-append "nat_le (list_len (c_p4_hbytes " Dn " " (mm (term n)) ")) (c_p4_hlen " Dn " " (mm (term n))
																") = sx_True")))
													(iota 0 1 heaps))
												(if (> nt 0) (list (eqn 'sxy_nc `(c_bk_ncell ,Old) (term ncell))) '())
												(concat-map
													(λ (n)
														(list (list (name "sxy_nat" n) `(fact (sx_isNat ,(term n))) (string-append "sx_isNat " (mm (term n))))
															(eqn (name "sxy_inc" n) `(nat_inc ,(term n)) (term (+ n 1)))))
													(iota 0 1 nmax))
												(concat-map
													(λ (n)
														(list
															(eqn (name "sxy_hy" n) `(sx_head (c_irl_nth_or (c_bk_sig ,L (sx_Z)) ,(term n) (sx_tWord (sx_w1))))
																(sym-of (head (list-ref sig n))))
															(eqn (name "sxy_hv" n) `(sx_head (c_irl_nth_or (c_bk_dp ,Old) ,(term n) (sx_wordV (sx_Z))))
																(sym-of (head (list-ref dp n))))))
													(iota 0 1 k))
												(concat-map
													(λ (s)
														(lets ((r (list-ref rows s)) (cs (cells r)))
															(append
																(list (eqn (name "sxy_tl" s) `(c_irl_len (sx_arg3 ,(row s))) (term ncell))
																	(eqn (name "sxy_te" s) `(sx_head (sx_arg2 ,(row s))) (sym-of (head (caddr r)))))
																(map
																	(λ (n)
																		(eqn (name "sxy_tc" s "x" n) `(sx_head (c_irl_nth_or (sx_arg3 ,(row s)) ,(term n) (sx_wordV (sx_Z))))
																			(sym-of (head (list-ref cs n)))))
																	(iota 0 1 ncell)))))
													(iota 0 1 nt))))
										(eval-goals (map (λ (g) (if (eq? (car (cadr g)) 'fact) (list (car g) (cadr g)) (cons (car g) (cadr g)))) goals))
										(prem (string-append "sxc_bkPrem " Lt " " Dt))
										# B at m from B0, the step S and I at each n below m
										(chain
											(λ (base step inst m)
												(fold (λ (acc n) `(ax_mp ,(inst n) (ax_mp ,acc (ax_mp ,(name "sxy_inc" n) (ax_mp ,(name "sxy_nat" n) ,step)))))
													base (iota 0 1 m))))
										(kd (λ (hy hv ty) `(ax_mp ,hv (ax_mp ,hy ,(caddr (assq (head ty) kinds))))))
										(hJ `(ax_mp
											,(chain 'sxc_bkJB0 'sxc_bkJS
												(λ (n)
													`(ax_mp (!! ax_gen j (exp (Lmpd (La1i ,(kd (name "sxy_hy" n) (name "sxy_hv" n) (list-ref sig n)))
														(Lmpd (Lsyl sxc_bkJhV anr) (Lsyl sxc_kdH (Lsyl sxc_bkJhY anr))))))
														(!! sxc_bkJIi j)))
												k)
											(ax_mp sxy_dp (ax_mp sxy_k (!! sxc_bkJn j)))))
										(cell-bound
											(λ (s)
												(let ((ty (caddr (list-ref rows s))))
													(chain 'sxc_bkCB0 'sxc_bkCS
														(λ (n)
															`(ax_mp (!! ax_gen t (exp (Lmpd (La1i ,(kd (name "sxy_te" s) (name "sxy_tc" s "x" n) ty))
																(Lmpd (Lsyl sxc_bkThV anr) (Lsyl sxc_kdH (La1i mEqId))))))
																(!! sxc_bkCIi t)))
														ncell))))
										(hT (if (= nt 0)
											'(ax_mp sxy_nt (!! sxc_bkT0 s t))
											`(ax_mp
												,(chain 'sxc_bkOB0 'sxc_bkOS (λ (s) `(ax_mp ,(cell-bound s) (ax_mp ,(name "sxy_tl" s) sxc_bkTat))) nt)
												(ax_mp sxy_nc (ax_mp sxy_nt (!! sxc_bkTn s t))))))
										(hH `(ax_mp
											,(chain 'sxc_bkHB0 'sxc_bkHS
												(λ (n)
													`(ax_mp (!! ax_gen k (exp (mEqTrd (Lsyl sxc_bkHc anr) (La1i ,(name "sxy_hl" n))))) (!! sxc_bkHIi k)))
												heaps)
											(ax_mp ,(if (= heaps 0) 'sxc_bkHu0 'sxc_bkHu1) (ax_mp sxy_nh (ax_mp sxy_tyD (!! sxc_bkHn k))))))
										(proof `(ax_mp (iani (iani (iani (iani (ax_mp sxy_tyL sxy_cvL) (ax_mp sxy_tyD sxy_cvD)) ,hJ) ,hT) ,hH) sxy_cv))
										# the literal statements to those at sxy_L and sxy_D and back, by unfolding
										(conv
											(λ (n from to)
												(string-append "(theorem P " n " () #\"" from " -> " to "\" 'Lid)\n")))
										(tyL (λ (x) (string-append "sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) " x)))
										(tyD (λ (x) (string-append "sx_isc_Data sxt_c_CodeVal " x)))
										(fs (sys-fs sys))
										(claim
											(string-append "import \"" tree "/bootstrap/sx/eval/lemmas.mm0\";\nimport \"" tree "/cmd/bke2e.mm0\";\n"
												"def sxy_L: class = $ " Lt " $;\ndef sxy_D: class = $ " Dt " $;\n"
												(string-concatenate
													(map (λ (g) (string-append "theorem " (symbol->string (car g)) ": $ " (caddr g) " $;\n")) goals))
												"theorem sxy_premises: $ " prem " $;\n"))
										(proof-scm
											(string-append
												"(import (owl toplevel) (core file) (core main) (only (bootstrap sx eval eval) sx-eval-goals) (only (cmd driver chunk) auto-options) "
												"(prefix (only (bootstrap sx eval lemmas) F) lemmas:) (prefix (only (cmd bke2e) F) bke2e:))\n"
												"(define P (proof-file \"claim.mm0\"))\n(import-unit P lemmas:F)\n(import-unit P bke2e:F)\n"
												"(def P pub sxy_L () class #\"" Lt "\")\n(def P pub sxy_D () class #\"" Dt "\")\n"
												# the parametric types among the constructors, as a fact's arguments are evaluated
												"(generate P (λ (env param) (sx-eval-goals env 'sxy '" (str eval-goals) "\n"
												"\t(let ((o (auto-options env))) (cons (cons 'ctors (append '(sxt_c_Block sxt_c_Seq) (cdr (assq 'ctors o))))\n"
												"\t\t(cons (cons 'intros (append '" (str intros) " (cdr (assq 'intros o)))) o))))))\n"
												(conv "sxy_cvL" (tyL Lt) (tyL "sxy_L"))
												(conv "sxy_cvD" (tyD Dt) (tyD "sxy_D"))
												(conv "sxy_cv" "sxc_bkPrem sxy_L sxy_D" prem)
												"(theorem P pub sxy_premises () #\"" prem "\" '" (str proof) ")\n"
												"(define main (proof-main P))\n")))
									(cond
										((not (write-file-string fs (string-append dir "/claim.mm0") claim)) (err 3 "cannot write " dir "/claim.mm0"))
										((not (write-file-string fs (string-append dir "/proof.scm") proof-scm)) (err 3 "cannot write " dir "/proof.scm"))
										(else 0)))))))))))
