# `const` from `go` to `next`
#
#   lc_const_at                the way, with the record read
#   lc_const                   the theorem
(define-library (backend baseline proof loop-const-next)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-inside) keeps-All to-All)
		(only (backend baseline proof loop-gone) run-text)
		(only (backend baseline proof loop-go) go-state go-inside go-facts rename)
		(prefix (only (backend baseline proof loop-go) F) backend/baseline/proof/loop-go:)
		(prefix (only (backend baseline proof loop-const-walk) F) backend/baseline/proof/loop-const-walk:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-const-next"))
		(import-unit F backend/baseline/proof/loop-go:F)
		(import-unit F backend/baseline/proof/loop-const-walk:F)
		(define cat string-append)
		(define (of s p) (list 'Lsyl s p))
		(define (path . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (of (car ps) (loop (cdr ps))))))
		(define (lift s) (list 'yz_lift s))
		(define (over vs s) (foldr (λ (v s) (list '!! 'opsElim v s)) (list 'exp s) vs))
		(define (at-block b m) (cat "pair bln_" b " (pair (yp_1 A) (pair " m " Tr))"))
		(define here (at-block "go" "M"))
		(define zs '(z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17))
		(define classes '(P L Exit All Ends Tr O W Y F A In Stop C Z U J H End Source B M class))
		# what the compiler is, and the run up to here
		(define given
			(list '(has "blb_has P") keeps-All '(links "Q → yw_links P L") '(alone "Q → yw_alone L") '(refuses "lc_refuses Exit") '(su "is_set M") '(sh "is_set Tr") (list 'l (cat "lc_layer All L A" run-text)) '(rows "yj_rows L Source A")
				'(src "yi_memory Source") '(ob "bytes_seq O Y") '(i0 "lc_moved O In Source ∧ Stop = pAdd In Y") '(bl "Q → pr z1 z3 ∈ W → word_below (natv Z) z1") (list 'inn (cat "Q → " here " ∈ All"))
				'(hm "Q → yp_field M A blf_held = mz") '(hd "Q → yw_get M (pAdd A #24) = #1")))
		(define to (list 'to (cat "Q ∧ ((yi_memory q ∧ yv_state q A" run-text ") ∧ (lc_next O W Y F Z In A H B C U J q ∧ " (at-block "next" "q") " ∈ All)) → " (at-block "next" "q") " ∈ " to-All)))
		# the state stands at f, behind the record at p
		(define state (rename '(("q" "f")) go-state))
		(define inside (rename '(("q" "f")) go-inside))
		(define (word n) (cat "yw_get Source (pAdd (pAdd In p) #" n ")"))
		(define at-const (cat "((sx_isNat y ∧ (sx_isNat w ∧ sx_isNat a)) ∧ ((" (word "24") " = natv y ∧ " (word "8") " = natv w) ∧ (" (word "56") " = natv a ∧ " (word "16") " = mz))) ∧ ((yb_bits (natv w) (natv a) ∧ k = yb_let (natv y) (yb_const (natv w) (natv a)) h) ∧ (lc_body O W Y F v c h (yb_set g (natv y) (yb_bv (natv w))) u d ∧ (u = pAdd p #64 ∧ ¬ paLT Stop (pAdd (pAdd In p) #64))))"))
		(define used '(v c e d f i g r x y w a h u)) # as `lc_const_row` has them
		(define Q1 (cat "((Q ∧ " state ") ∧ " inside ")"))
		(define nats '(Lsyl (Lsyl anl anl) cn))
		(define words '(Lsyl (Lsyl anr anl) cn))
		(define behind '(Lsyl (Lsyl anr anr) cn))
		(define F
			(add-decls F
				(list
					(apply lemma (append (list 'lc_const_at 'local
						(append (list classes (append '(bound) (append used '(p k set))) (list 'Q (cons 'wff (append used '(p k)))) (append '(bound n t j q) (append zs '(set)))) (append given (list (list 'sg (cat "Q → " state)) (list 'ins (cat "Q → " inside)) (list 'cn (cat "Q → " at-const)) to)))
						(cat "Q → " here " ∈ " to-All))
						(append go-facts
							(list
								(list 'st "Q → lc_state O W Y F Z In A H B C U J M v c e d f i u1" '(Lsyl anl sg)) (list 'pt "Q → pNat p ∧ lc_taken Source In M A p f" (of (path 'anl 'anl) 'ins))
								(list 'pu "Q → f = u" (of 'lc_taken_behind (list 'iand 'pt (list 'iand (of (path 'anr 'anr) words) (of (path 'anl 'anr) behind)))))
								(list 'nx "Q → yp_field M A blf_next = pAdd In f" (path 'anr 'anl 'anl 'lc_state_is 'st)) '(cu "f = u → pAdd In f = pAdd In u" (by congr)) '(nn "Q → yp_field M A blf_next = pAdd In u" (mEqTrd nx (Lsyl cu pu)))
								(list 'op "Q → lc_open W M A H B C U Z e v d (single_class (rbe_node (yb_let (natv y) (yb_const (natv w) (natv a)) h) r x i))" (list 'mpbid (of 'lc_node_as (of (path 'anr 'anl 'anr) 'cn)) (of (path 'anr 'anr) 'ins)))
								(list 'lw_row_sink_const 'has 'keeps 'links 'alone 'su 'sh 'l 'rows 'kn (path 'anl 'lc_taken_op 'anr 'pt) 'hd
									(append '(!! lc_const_row) (append used (append '(n t j q) (append zs
										(append '(has keeps) (append (map lift '(links)) (append '(sh l)
											(append (map lift (list 'm 'b 's 'bl 'st 'hm (of (path 'anr 'anl 'anr) 'ins) nats (of (path 'anl 'anl 'anr) 'cn) 'op (of 'anl behind) 'pu (of (path 'anr 'anr 'anl) 'ins)))
												(append '((yz_lift alone) su (yz_lift inn) anr)
													(append (map lift (list (path 'anl 'lc_taken_is 'anr 'pt) (of (path 'anl 'anl) words) (of (path 'anr 'anl) words) (of (path 'anl 'anr) words) 'nn (of (path 'anl 'anl 'anr) 'ins)))
														'(refuses (Lsyl to (iand (Lsyl anl anl) anr))))))))))))))))))
					(apply lemma (append (list 'lc_const 'pub
						(append (list '(Q wff) classes '(bound z1 z3 q set)) (append given (list '(iv "Q → lc_go O W Y F Z In A H B C U J Source M") to)))
						(cat "Q → " here " ∈ " to-All))
						(append go-facts
							(list
								(list 'pt (cat Q1 " → pNat p ∧ lc_taken Source In M A p f") (path 'anl 'anl 'anr))
								(list 'ho (cat Q1 " → yw_get Source (pAdd In p) = #1") (list 'mEqTrd (list 'opsSym (path 'anr 'lc_taken_op 'anr 'pt)) (lift (lift 'hd))))
								(list 'rd (cat Q1 " → yj_read Source Source A In Stop") 'lc_read_self)
								(list 'ch (cat Q1 " → lc_const_here Source Stop (pAdd In p) O W Y F v c k g p d") (list 'lc_const_read 'src 'ob 'i0 'rd(list 'iand (lift (lift '(lc_in_nat m b s))) '(Lsyl anl pt)) (path 'anl 'anr 'anl 'anr) 'ho))
								(list 'cu (cat "lc_const_here Source Stop (pAdd In p) O W Y F v c k g p d → ∃ y ∃ w ∃ a ∃ h ∃ u (" at-const ")") 'Lid)
								(list 'go (cat Q1 " ∧ (" at-const ") → " here " ∈ " to-All)
									(let ((up3 (λ (s) (lift (lift (lift s))))))
										(append '(!! lc_const_at) (append used (append '(p k n0 t0 j0 q) (append '(z1 y2 z3) (append (cdddr zs)
											(append '(has keeps) (append (map up3 '(links alone)) (append '(refuses su sh l rows src ob i0) (append (map up3 '(bl inn hm hd))
												'((yz_lift (Lsyl anr anl)) (yz_lift anr) anr (Lsyl to (iand (Lsyl (Lsyl anl (Lsyl anl anl)) anl) anr))))))))))))))
								(list 'g1 (cat Q1 " → ∃ y ∃ w ∃ a ∃ h ∃ u (" at-const ") → " here " ∈ " to-All) (over '(y w a h u) 'go))
								(list 'g2 (cat Q1 " → " here " ∈ " to-All) '(by taut g1 cu ch))
								'(!! lc_go_case v c e d f i p k g s1 r x hm iv g2)))))
					)))
		))
