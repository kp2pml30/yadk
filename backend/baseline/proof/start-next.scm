# The state of `ys_N` at the first `next` is one from which `yh_keeps_all` goes on, where the memory there is the one that the tables are compared with; and what the tables, the input and the output hold
(define-library (backend baseline proof start-next)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof safe) fact-theorem)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof start-shape) head-words)
		(only (backend baseline proof record-forms) in-arena at op-at open change)
		(only (backend baseline proof closed) picked)
		(rename (only (backend baseline proof states) theorem all-of number-of-block name-with) (theorem named))
		(only (backend baseline proof formulas) fixed-wffs moving-wffs table-wffs state-wffs run-names add-decls decls-text)
		(prefix (only (backend baseline proof logged) F) backend/baseline/proof/logged:)
		(prefix (only (backend baseline proof read) F) backend/baseline/proof/read:)
		(prefix (only (backend baseline proof start-keeps) F) backend/baseline/proof/start-keeps:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-next"))
		(import-unit F backend/baseline/proof/read:F)
		(import-unit F backend/baseline/proof/logged:F)
		(import-unit F backend/baseline/proof/start-keeps:F)
		(define str string-append)
		(define text term->text)
		(define run (append run-names '(class)))
		(define (of-run name mem) (ilist name mem run-names))
		(define (here t) (if (pair? t) (cons (car t) (map here (cdr t))) (if (eq? t 'Source) 'M t))) # with the memory at that `next` for Source
		(define order '(3 5 13 14 15 6 7 2 8 9 10 11))
		(define (entry k) (list 'wceq (at 'M (+ (field "order") (* 8 k))) (num (list-ref order k))))
		(define words
			(append (map entry (iota 0 1 12))
				(list (list 'wceq (at 'M (field "gen")) '(mz)) (list 'wceq (at 'M op-at) '(mz)) (list 'wceq (at 'M open) 'Opens) (list 'wceq (at 'M change) 'Opens_end)
					(list 'yv_table 'M (in-arena (field "places")) (in-arena (field "known")) '(mz)) (list 'wceq (at 'M (field "pos")) (list 'pAdd 'Out (num 186))) '(yj_rows L M A) '(pNat A) '(pNat Opens) '(pNat Opens_end))))
		# the words at the start of the output: the ELF header, its 2 program headers without the sizes that `sink-finish` puts in, and the first code
		(define (out-word w) (list 'wceq (list 'yw_get 'M (if (= 0 (car w)) 'Out (list 'pAdd 'Out (num (car w))))) (num (cdr w))))
		(define header (all-of (map out-word head-words)))
		(define goals (list (all-of (fixed-wffs 'M)) (all-of (moving-wffs 'M)) (all-of words) header))
		(define F (add-decls F (list (fact-theorem 'ys_next_words 'start_next '((1 A 64)) '() goals))))
		(define F (add-decls F (list (list 'def 'ys_header 'pub (def-text 'ys_header '((M Out class)) 'wff (text header)) #false))))
		(define given
			(list '(Q wff) (append '(L M) run) '(m "Q → yi_memory M") '(p1 "Q → yb_bits u40 A") (list 's (str "Q → " (text (of-run 'ys_state 'M)))) (list 'f (str "Q → " (text (ilist 'yv_at_start_next 'L 'M run-names))))))
		(define facts '(ys_next_words m p1 s f))
		(define (word-at t) (list 'Lsyl (picked (all-of words) (λ (x) (equal? x t))) (list 'anld (list 'anrd (list 'anrd facts)))))
		(define tables (table-wffs 'M))
		(define state (of-run 'yv_state 'M))
		(define (statement x) (str "Q → " (text x)))
		(define F
			(add-decls F
				(list
					(named 'ys_next_state 'pub given (statement (here state))
						(list ':steps
							(list 'u (str (text (of-run 'ys_state 'M)) " → " (text (car (state-wffs 'M))) " ∧ (" (text (cadr (state-wffs 'M))) " ∧ (" (text (cons 'ys_split (reverse (cdr (reverse run-names))))) " ∧ " (text (last (state-wffs 'M) #false)) "))") 'Lid)
							(list 'x (statement (caddr (state-wffs 'M))) (list 'anld facts))
							(list 'y (statement (cadddr (state-wffs 'M))) (list 'anld (list 'anrd facts)))
							(list 't (str (text (last (state-wffs 'M) #false)) " → " (text (all-of tables))) 'Lid)
							'(e "Q → yv_alike M M In Stop" yv_alike_self)
							(list 'v (statement (all-of (map here tables))) '(by taut u s t e))
							(list 'w (statement (here (last (state-wffs 'M) #false))) 'v)
							(list 'z (statement (all-of (map here (state-wffs 'M)))) '(by taut u s x y w))
							'z))
					(named 'ys_next_input 'pub given "Q → yv_alike Source M In Stop"
						(list ':steps
							(list 'u (str (text (of-run 'ys_state 'M)) " → " (text (car (state-wffs 'M))) " ∧ (" (text (cadr (state-wffs 'M))) " ∧ (" (text (cons 'ys_split (reverse (cdr (reverse run-names))))) " ∧ " (text (last (state-wffs 'M) #false)) "))") 'Lid)
							(list 't (str (text (last (state-wffs 'M) #false)) " → " (text (all-of tables))) 'Lid)
							'(by taut u s t)))
					(named 'ys_next_rows 'pub given "Q → yj_rows L M A" (list ':steps (word-at '(yj_rows L M A))))
					(named 'ys_next_header 'pub given "Q → ys_header M Out" '(:steps (anrd (anrd (anrd (ys_next_words m p1 s f))))))
					(named 'ys_next_pos 'pub given (statement (list 'wceq (at 'M (field "pos")) (list 'pAdd 'Out (num 186)))) (list ':steps (word-at (list 'wceq (at 'M (field "pos")) (list 'pAdd 'Out (num 186))))))
					(named 'ys_next_places 'pub given (statement (list 'wa '(pNat A) (list 'wa (list 'wceq (at 'M (field "gen")) '(mz)) (list 'yv_table 'M (in-arena (field "places")) (in-arena (field "known")) '(mz)))))
						(list ':steps
							(list 'iand (word-at '(pNat A)) (list 'iand (word-at (list 'wceq (at 'M (field "gen")) '(mz))) (word-at (list 'yv_table 'M (in-arena (field "places")) (in-arena (field "known")) '(mz)))))))
					(named 'ys_next_order 'pub given (statement (all-of (cons '(pNat A) (map entry (iota 0 1 12)))))
						(list ':steps
							(list 'w (statement (all-of words)) (list 'anld (list 'anrd (list 'anrd facts))))
							'(by taut w))))))

		# --No branch is open and nothing is changed
		(theorem F ys_inside_none ((R K P class)) #"(pNat P ∧ pNat K) ∧ paLT mz K → ¬ yv_inside R K P P"
			(proof
				(i #"yv_inside R K P P → pNat R ∧ (¬ paLT R P ∧ ¬ paLT P (pAdd R K))" Lid)
				(l #"((pNat P ∧ pNat K) ∧ pNat R) ∧ (paLT mz K ∧ ¬ paLT R P) → paLT P (pAdd R K)" (by lia :cert ((0 1) (1 1))))
				(by taut i l)))
		(theorem F ys_log_none0 ((Q wff) (M A Count O Oe Out End class) (bound r s set) (o #"Q → pNat O") (e #"Q → pNat Oe")) #"Q → yj_log M A Count O O Oe Oe Out End"
			(proof
				(k1 #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) ∧ paLT mz (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))" (by lia))
				(k2 #"pNat (Tb0 (Tb0 (Tb0 (Tb1 u1)))) ∧ paLT mz (Tb0 (Tb0 (Tb0 (Tb1 u1))))" (by lia))
				(n1 #"(pNat O ∧ pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) ∧ paLT mz (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) → ¬ yv_inside r (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) O O" ys_inside_none)
				(n2 #"(pNat Oe ∧ pNat (Tb0 (Tb0 (Tb0 (Tb1 u1))))) ∧ paLT mz (Tb0 (Tb0 (Tb0 (Tb1 u1)))) → ¬ yv_inside r (Tb0 (Tb0 (Tb0 (Tb1 u1)))) Oe Oe" ys_inside_none)
				(a #"Q → yv_inside r (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) O O ∧ yl_div (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) O r → yj_mark (yw_get M r) Oe Oe ∧ yj_branch M r (Tb0 (Tb0 (Tb1 u1))) Out End" (by taut k1 n1 o))
				(b #"Q → (yv_inside r (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) O O ∧ yl_div (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) O r) ∧ ((yv_inside s (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) O O ∧ yl_div (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) O s) ∧ ¬ paLT s r) → ¬ paLT (yw_get M s) (yw_get M r)" (by taut k1 n1 o))
				(c #"Q → yv_inside r (Tb0 (Tb0 (Tb0 (Tb1 u1)))) Oe Oe ∧ yl_div (Tb0 (Tb0 (Tb0 (Tb1 u1)))) Oe r → yj_change M A Count r" (by taut k2 n2 e))
				(a1 #"Q → yj_branches M O O Oe Oe Out End" (!! iald r a))
				(b1 #"Q → yj_rising M O O" (!! iald r (!! iald s b)))
				(c1 #"Q → yj_changes M A Count Oe Oe" (!! iald r c))
				(iand a1 (iand b1 c1))))
		(theorem F ys_log_none ((Q wff) (M A Count O Oe Out End class) (o #"Q → pNat O") (e #"Q → pNat Oe")) #"Q → yj_log M A Count O O Oe Oe Out End" (proof (!! ys_log_none0 r s o e)))
		(define log-run '(A Count Opens Opens_end Out End))
		(define arguments "(sxd_from1 (sxd_cons (pr (yb_bv u40) A) mz))")
		(define (ne x) (bkM-ne (number-of-block 'next) (number-of-block x)))
		(define set-next (list 'ax_mp (bkM-nat (number-of-block 'next)) 'yn_number))
		(define set-arguments '(yz_set_from1 (yz_set_cons yr_pr_set (ax_mp pZeroNat yn_number))))
		(define F
			(add-decls F
				(list
					(named 'ys_next_log 'pub given (statement (ilist 'yj_all 'M log-run))
						(list ':steps
							(list 'o (statement (list 'wceq 'Opens (at 'M open))) (list 'opsSym (word-at (list 'wceq (at 'M open) 'Opens))))
							(list 'c (statement (list 'wceq 'Opens_end (at 'M change))) (list 'opsSym (word-at (list 'wceq (at 'M change) 'Opens_end))))
							(list 'l "Q → yj_log M A Count Opens Opens Opens_end Opens_end Out End" (list 'ys_log_none (word-at '(pNat Opens)) (word-at '(pNat Opens_end))))
							(list 'e (str (text (list 'wa (list 'wceq 'Opens (at 'M open)) (list 'wceq 'Opens_end (at 'M change)))) " → (yj_log M A Count Opens Opens Opens_end Opens_end Out End ↔ "
									(text (list 'yj_log 'M 'A 'Count 'Opens (at 'M open) 'Opens_end (at 'M change) 'Out 'End)) ")") '(by congr))
							(list 'k (statement (list 'yj_log 'M 'A 'Count 'Opens (at 'M open) 'Opens_end (at 'M change) 'Out 'End)) '(by taut o c l e))
							'k))
					(named 'ys_next_op 'pub given (statement (list 'yv_op (at 'M op-at)))
						(list ':steps
							(list 'e (statement (list 'wceq '(mz) (at 'M op-at))) (list 'opsSym (word-at (list 'wceq (at 'M op-at) '(mz)))))
							'(z0 "(pNat mz ∧ pNat (Tb0 (Tb0 (Tb1 u4)))) ∧ ¬ paLT (Tb0 (Tb0 (Tb1 u4))) mz" (by lia))
							'(y0 "(pNat mz ∧ pNat mz) ∧ ¬ paLT mz mz" (by lia))
							'(z "yl_le mz (Tb0 (Tb0 (Tb1 u4)))" z0) '(y "yl_le mz mz" y0)
							'(o0 "yv_op mz" (by taut y z (yv_op mz)))
							'(yv_op_at e (La1i o0))))
					# such a state is in the other 2 invariants of the loop
					(named 'ys_J2_at 'pub (list '(Q wff) (append '(M H) (append log-run '(class))) '(sm "is_set M") '(sh "is_set H") (list 'k (statement (ilist 'yj_all 'M log-run))))
						(str "Q → pair bln_next (pair " arguments " (pair M H)) ∈ (" (text (cons 'yj_J2 log-run)) ")")
						(list ':steps (list 'yj_J2_in set-next set-arguments 'sm 'sh (cons 'yj_fine_else (append (map ne '(save first_arm_82 undo restore sink_arm)) '(k))))))
					(named 'ys_J1_at 'pub (list '(Q wff) '(M H A class) '(sm "is_set M") '(sh "is_set H") (list 'o (statement (list 'yv_op (at 'M op-at)))))
						(str "Q → pair bln_next (pair " arguments " (pair M H)) ∈ yj_J1 A M")
						(list ':steps (list 'yj_J1_in set-next set-arguments 'sm 'sh '(iand yj_tables_self (orrd o))))))))
		(define mm0
			(decls-text F '("read.mm0" "logged.mm0" "start-keeps.mm0")
				"Written by `../tests/safe.sh`: the state at the first `next` is one of the loop's invariant; what the tables, the input and the output hold there"))
))
