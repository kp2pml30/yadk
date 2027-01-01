# What is only read stays: `yj_J1`, the states whose tables are as in the memory Source at the start and whose item has an op, unless its place has the text of a refusal.
# `yj_reads`: in such a state of `yr_any` the tables and the input are as at the start, for proofs on what the compiler reads
(define-library (backend baseline proof read)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof formulas) add-decls decls-text run-names state-term)
		(rename (only (backend baseline proof states) theorem name-with name-of members all-of number-of-block groups-of joined-up sets as-sets variables-of arguments-of ok-of parts-of state-pair block-name)
			(theorem named))
		(only (backend baseline proof closed) state-class end-parts set-of-block set-of-list set-proof picked)
		(only (backend baseline proof record-forms) over-item at op-at)
		(prefix (only (backend baseline proof kept) F) backend/baseline/proof/kept:)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:))
	(export F mm0 good-at in-J1 read-end kind-of-read joined-text first-is?)
	(begin
		(define F (unit "backend/baseline/proof/read"))
		(import-unit F backend/baseline/proof/kept:F)
		(import-unit F backend/baseline/proof/members:F)
		(define str string-append)
		(define text term->text)
		(define (bln name) (list (name-with "bln_" name)))
		(define (joined-text between xs) (if (null? (cdr xs)) (car xs) (str (car xs) between (joined-text between (cdr xs)))))
		(define item (text (at 'M op-at)))
		# `B = x ∨ ...` for the blocks that write over the item
		(define (over-text b) (joined-text " ∨ " (map (λ (x) (str b " = " (text (bln x)))) over-item)))

		# --The class
		(define F
			(add-decls F
				(list
					(list 'def 'yj_over 'pub (str "def yj_over (B: class): wff = $ " (over-text "B") " $;") #false)
					(list 'def 'yj_good 'pub (str "def yj_good (B M A Source: class): wff = $ yj_tables Source M A ∧ (yj_over B ∨ yv_op (" item ")) $;") #false))))
		(define F (add-decls F (state-class 'yj_J1 '(A Source) (λ (b a m _) (str "yj_good " b " " m " A Source")))))
		(theorem F yj_good_same ((B C X Y M N A Source class)) #"B = C ∧ (X = Y ∧ M = N) → (yj_good B M A Source ↔ yj_good C N A Source)" (proof (by congr)))
		(theorem F yj_good_tables ((B M A Source class)) #"yj_good B M A Source → yj_tables Source M A" (proof anl))
		(theorem F yj_same_tables ((M N A Opens Out class)) #"yj_same M N A Opens Out → yj_tables M N A" (proof anl))
		(define F
			(add-decls F
				(map
					(λ (b)
						(define n (text (bln b)))
						(named (name-with "yj_over_" b) 'local '((Q wff) (N class)) (str "Q → yj_over " n " ∨ yv_op N")
							(list ':steps (list 'e (str n " = " n) 'mEqId) (list 'd (str (over-text n) " → yj_over " n) 'Lid) '(by taut e d))))
					over-item)))
		# yj_item_B: at a block that writes no text over it, the item has an op
		(define (item-of b)
			(define name (name-of b))
			(define n (text (bln name)))
			(define ns (map (λ (x) (name-with "n" x)) over-item))
			(named (name-with "yj_item_" name) 'local '((M A Source class)) (str "yj_good " n " M A Source → yv_op (" item ")")
				(cons ':steps
					(append (zip (λ (s x) (list s (str "¬ " n " = " (text (bln x))) (bkM-ne (number-of-block name) (number-of-block x)))) ns over-item)
						(list (list 'd (str "yj_over " n " → " (over-text n)) 'Lid)
							(list 'g (str "yj_good " n " M A Source → yj_tables Source M A ∧ (yj_over " n " ∨ yv_op (" item "))") 'Lid)
							(append '(by taut d g) ns))))))
		(define F (add-decls F (map item-of (filter (λ (b) (not (memq (name-of b) over-item))) members))))

		# --For `goes-theorems`
		(define (first-is? name) (λ (t) (and (pair? t) (eq? (car t) name))))
		# the proof of an end, where FROM is the proof of `yj_good` from what holds at the start
		(define (read-end from)
			(λ (x name)
				(define e (end-parts x))
				(define to (vector-ref e 1))
				(define says (caddr (caddr (vector-ref e 0))))
				(define says-of '(Lsyl anr anr))
				(define tables
					(cond
						((picked says (first-is? 'yj_tables)) => (λ (p) (list 'Lsyl p says-of)))
						(else (list 'Lsyl 'yj_same_tables (list 'Lsyl (picked says (first-is? 'yj_same)) says-of)))))
				(define here (list 'Lsyl from 'anl))
				(list 'yj_J1_in (set-of-block to) (set-of-list (vector-ref e 2)) (set-proof (vector-ref e 3)) (set-proof (vector-ref e 4))
					(list 'iand (list 'yj_tables_then (list 'Lsyl 'yj_good_tables here) tables)
						(cond
							((memq to over-item) (name-with "yj_over_" to))
							((picked says (first-is? 'yv_op)) => (λ (p) (list 'orrd (list 'Lsyl p says-of))))
							(else (list 'orrd (list 'yv_op_at (list 'opsSym (list 'Lsyl 'anl says-of)) (list 'Lsyl (name-with "yj_item_" name) here)))))))))
		(define (good-at b mem) (list 'yj_good b mem 'A 'Source))
		(define kind-of-read (vector "yj" '() '(yj_J1 A Source) (λ (name b args mem) (good-at b mem)) (λ (h name from) #false) (read-end 'anr) '(yj_good_same)))
		(define in-J1 (list "(yj_J1 A Source)" 'yj_J1_on (text (good-at '(cv q) '(cv v)))))

		# --What the next layer takes
		(def F yj_read ((M N A In Stop class)) wff #"yj_tables M N A ∧ yv_alike M N In Stop")
		(define state (state-term 'M))
		(define tables (cons 'yv_tables (cdr state)))
		(define run (append run-names '(class)))
		(define run-of (foldr (λ (x r) (str " " (symbol->string x) r)) "" run-names))
		(define says "yv_alike Source v In Stop")
		(define F
			(add-decls F
				(list
					(named 'yj_input_of 'local (list (cons 'M run)) (str (text state) " → yv_alike Source M In Stop")
						(list ':steps (list 'a (str (text state) " → " (text tables)) (list 'by 'taut state)) (list 'b (str (text tables) " → yv_alike Source M In Stop") (list 'by 'taut tables)) '(Lsyl b a))))))
		(define any-state (cons 'L (append run-names '((cv q) (pair (cv y) (pair (cv v) (cv w)))))))
		(define any-binders (list (cons 'L run) '(q y v w set)))
		# yj_input_B: the input of a state at the start of B
		(define (input-of b)
			(define vars (sets (variables-of b)))
			(define is (text (cons (name-with "yr_is_" (name-of b)) any-state)))
			(define ok (as-sets (ok-of b)))
			(define eq (list 'wceq '(pair (cv y) (pair (cv v) (cv w))) (as-sets (state-pair b))))
			(define E (as-sets (arguments-of b)))
			(define (existing vs) (str (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" vs) "(" (text (list 'wa eq ok)) ")"))
			(define opened # without 1 variable after the other
				(let loop ((vs (reverse vars)) (i 1) (inner '()) (last 'g0) (steps '()))
					(if (null? vs) (cons last (reverse steps))
						(let ((name (name-with "g" i)) (inner (cons (car vs) inner)))
							(loop (cdr vs) (+ i 1) inner name (cons (list name (str "(" (existing inner) ") → " says) (list '!! 'eex (car vs) last)) steps))))))
			(define statement (str is " → " says))
			(list
				(named (name-with "yj_input0_" (name-of b)) 'local (append any-binders (list (cons 'bound (append vars '(set))))) statement
					(cons ':steps
						(append
							(list (list 'o (text (list 'wi ok (all-of (map as-sets (parts-of b))))) 'Lid)
								(list 's (str (text (as-sets state)) " → yv_alike Source vm In Stop") 'yj_input_of)
								(list 'e (text (list 'wi eq (list 'wa (list 'wceq '(cv y) E) '(wa (wceq (cv v) (cv vm)) (wceq (cv w) (cv vh)))))) (list 'yg_same_state (set-of-list E)))
								(list 'c (str "v = vm → (" says " ↔ yv_alike Source vm In Stop)") '(by congr))
								(list 'g0 (str (text (list 'wa eq ok)) " → " says) '(by taut o s e c)))
							(append (cdr opened)
								(list (list 'is (str is " → " (text (list 'wceq '(cv q) (block-name b))) " ∧ " (existing vars)) 'Lid) (list 'by 'taut 'is (car opened)))))))
				(named (name-with "yj_input_" (name-of b)) 'local any-binders statement (list ':steps (ilist '!! (name-with "yj_input0_" (name-of b)) vars)))))
		(define F (add-decls F (foldr (λ (b r) (append (input-of b) r)) '() members)))
		(define F (add-decls F (joined-up 'yj_input any-binders '() any-state says 'yr_any (groups-of "yr_group_" members))))
		(define F
			(add-decls F
				(list
					(named 'yj_reads 'pub any-binders
						(str (text (cons 'yr_any any-state)) " ∧ pair q (pair y (pair v w)) ∈ yj_J1 A Source → yj_read Source v A In Stop")
						(list ':steps
							(list 'a (str (text (cons 'yr_any any-state)) " → " says) 'yj_input_yr_any)
							'(b "pair q (pair y (pair v w)) ∈ yj_J1 A Source → yj_good q v A Source" yj_J1_on)
							'(c "yj_good q v A Source → yj_tables Source v A" yj_good_tables)
							'(iand (Lsyl c (Lsyl b anr)) (Lsyl a anl)))))))
		(define mm0
			(decls-text F '("kept.mm0" "members.mm0")
				"Written by `../tests/safe.sh`: the states where what is only read is as at the start, `yj_J1`, and `yj_reads`: the tables and the input in such a state"))
))
