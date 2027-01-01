# What layer 1 has at a block, from that the state is in the class `K` of `lc_to`: for the blocks to which calls return, as the contracts don't say it
#
#   (known-theorems NAMES)     lk_BLOCK for each of NAMES: `lc_layer K ... → STATE ∈ K → FACTS`, where FACTS are those of `yr_ok_BLOCK` that need none of its parameters but the arena
(define-library (backend baseline proof loop-known)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof safe) replaced)
		(only (backend baseline proof formulas) add-decls run-names)
		(rename (only (backend baseline proof states) members name-of number-of-block name-with groups-of all-of parts-of ok-of parameters-of arguments-of block-name as-sets sets variables-of theorem) (theorem named))
		(only (backend baseline proof closed) set-of-block set-of-list block-of)
		(prefix (only (backend baseline proof read) F) backend/baseline/proof/read:)
		(prefix (only (backend baseline proof logged) F) backend/baseline/proof/logged:)
		(prefix (only (backend baseline proof loop-steps) F) backend/baseline/proof/loop-steps:))
	(export F known-theorems known-text)
	(begin
		(define F (unit "backend/baseline/proof/loop-known"))
		(import-unit F backend/baseline/proof/read:F)
		(import-unit F backend/baseline/proof/logged:F)
		(import-unit F backend/baseline/proof/loop-steps:F)
		(define str string-append)
		(define text term->text)
		(define run (foldr (λ (x r) (str " " (symbol->string x) r)) "" (cons 'L run-names)))
		(def F pub lc_left ((B class)) wff
			#"(B = bln_sink_float_1 ∨ B = bln_sink_float_2) ∨ (B = bln_sink_float_compare ∨ (B = bln_sink_float_to ∨ B = bln_sink_image))")
		(def F pub lc_layer ((K L A In Stop Blocks Count Opens Opens_end Out End Source class) (dummy q z set)) wff
			#"(K ⊆ yj_J1 A Source ∧ K ⊆ yj_J2 A Count Opens Opens_end Out End) ∧ ∀ q ∀ z (pair q z ∈ K → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source q z ∨ lc_left q)")
		(theorem F lk_sets ((K L A In Stop Blocks Count Opens Opens_end Out End Source class) (bound q z set))
			#"lc_layer K L A In Stop Blocks Count Opens Opens_end Out End Source → pair q z ∈ K → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source q z ∨ lc_left q"
			(proof
				(a #"lc_layer K L A In Stop Blocks Count Opens Opens_end Out End Source → ∀ q ∀ z (pair q z ∈ K → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source q z ∨ lc_left q)" (Lsyl anr Lid))
				(Lsyl (Lsyl (!! eal z) (!! eal q)) a)))
		(theorem F lk_at ((K L A In Stop Blocks Count Opens Opens_end Out End Source B Z class) (b #"is_set B") (z #"is_set Z"))
			#"lc_layer K L A In Stop Blocks Count Opens Opens_end Out End Source → pair B Z ∈ K → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B Z ∨ lc_left B"
			(proof
				(a #"lc_layer K L A In Stop Blocks Count Opens Opens_end Out End Source → pair q1 z1 ∈ K → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source q1 z1 ∨ lc_left q1" (!! lk_sets q1 z1))
				(t #"q1 = B ∧ z1 = Z → (yr_any L A In Stop Blocks Count Opens Opens_end Out End Source q1 z1 ↔ yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B Z)" yr_any_same)
				(c #"q1 = B ∧ z1 = Z → (pair q1 z1 ∈ K ↔ pair B Z ∈ K)" (by congr))
				(d #"q1 = B ∧ z1 = Z → (lc_left q1 ↔ lc_left B)" (by congr))
				(k #"q1 = B → z1 = Z → lc_layer K L A In Stop Blocks Count Opens Opens_end Out End Source → pair B Z ∈ K → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B Z ∨ lc_left B" (by taut a t c d))
				(k2 #"z1 = Z → lc_layer K L A In Stop Blocks Count Opens Opens_end Out End Source → pair B Z ∈ K → yr_any L A In Stop Blocks Count Opens Opens_end Out End Source B Z ∨ lc_left B" (ax_mp b (!! yi_val0 q1 k)))
				(ax_mp z (!! yi_val0 z1 k2))))
		# the memory of a state
		(theorem F lk_memory ((Y E M H class) (v w set) (y #"is_set Y") (e #"is_set E") (m #"is_set M") (h #"is_set H")) #"pair E (pair M H) = pair Y (pair v w) → v = M"
			(proof
				(a #"pair e1 (pair m1 h1) = pair y1 (pair v w) → v = m1" (by cases))
				(c #"(y1 = Y ∧ e1 = E) ∧ (m1 = M ∧ h1 = H) → (pair e1 (pair m1 h1) = pair y1 (pair v w) ↔ pair E (pair M H) = pair Y (pair v w))" (by congr))
				(d #"m1 = M → (v = m1 ↔ v = M)" (by congr))
				(k1 #"y1 = Y → e1 = E → m1 = M → h1 = H → pair E (pair M H) = pair Y (pair v w) → v = M" (by taut a c d))
				(k2 #"e1 = E → m1 = M → h1 = H → pair E (pair M H) = pair Y (pair v w) → v = M" (ax_mp y (!! yi_val0 y1 k1)))
				(k3 #"m1 = M → h1 = H → pair E (pair M H) = pair Y (pair v w) → v = M" (ax_mp e (!! yi_val0 e1 k2)))
				(k4 #"h1 = H → pair E (pair M H) = pair Y (pair v w) → v = M" (ax_mp m (!! yi_val0 m1 k3)))
				(ax_mp h (!! yi_val0 h1 k4))))

		(define run-classes (append (cons 'L run-names) '(Z class)))
		(define (is-term name b z) (str "yr_is_" (symbol->string name) run " " b " " z))
		(define (bln name) (str "bln_" (symbol->string name)))
		(define (vs-of b) (sets (variables-of b)))
		(define (some vs x) (str (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" vs) "(" x ")"))
		(define (state-is b z) (text (list 'wceq z (list 'pair (as-sets (arguments-of b)) '(pair (cv vm) (cv vh))))))
		# what `yr_is_BLOCK` says of a block B and Z
		(define (is-body b block z) (str (text block) " = " (bln (name-of b)) " ∧ " (some (vs-of b) (str (state-is b z) " ∧ " (text (as-sets (ok-of b)))))))
		(define F
			(add-decls F
				(map
					(λ (b)
						(define n (name-of b))
						(named (name-with "lk_num_" n) 'local (list (append (cons 'L run-names) '(B Z class)) (cons 'bound (append (vs-of b) '(set)))) (str (is-term n "B" "Z") " → B = " (bln n))
							(list ':steps (list 'i (str (is-term n "B" "Z") " → " (is-body b 'B 'Z)) 'Lid) '(Lsyl anl i))))
					members)))
		(define groups (groups-of "yr_group_" members))
		(define (not-block a b) (list (name-with "n" b) (str "¬ " (bln a) " = " (bln b)) (bkM-ne (number-of-block a) (number-of-block b))))
		(define (own-x? b) (let ((xs (filter (λ (x) (not (memq x '(M H)))) (variables-of b)))) (λ (t) (let loop ((t t)) (if (pair? t) (any loop t) (memq t xs))))))
		(define left '(sink_float_1 sink_float_2 sink_float_compare sink_float_to sink_image))
		(define (known-facts b) (all-of (filter (λ (t) (not ((own-x? b) t))) (parts-of b))))
		(define (known-text name) (text (known-facts (block-of name))))
		(define (known-theorem name)
			(define b (block-of name))
			(define args (arguments-of b))
			(define vs (sets (variables-of b)))
			(define facts (known-facts b))
			(define own (car (find (λ (g) (any (λ (c) (eq? (name-of c) name)) (cdr g))) groups)))
			(define (group-name g) (name-with (str "lk_" (symbol->string name) "_") (car g)))
			(define (in-tree top z) (ilist top 'L (append run-names (list (block-name b) z))))
			# what is so of a state Z of this block in the group G: it is the one of the block, or there is none
			(define (group-says g z) (if (eq? (car g) own) (str (text (in-tree (car g) z)) " → " (text (in-tree (name-with "yr_is_" name) z))) (str "¬ " (text (in-tree (car g) z)))))
			(define (group-theorem g)
				(define others (filter (λ (c) (not (eq? (name-of c) name))) (cdr g)))
				(named (group-name g) 'local (list run-classes) (group-says g 'Z)
					(cons ':steps
						(append
							(map (λ (c) (define n (name-of c)) (list (name-with "h" n) (str "¬ " (text (in-tree (name-with "yr_is_" n) 'Z))) (list 'mt (ilist '!! (name-with "lk_num_" n) (vs-of c)) (caddr (not-block name n))))) others)
							(list (append '(by taut) (append (map (λ (c) (name-with "h" (name-of c))) others) (list (in-tree (car g) 'Z)))))))))
			(define binders (append '(K L) (append run-names (append (filter (λ (x) (not (memq x '(M H A)))) (map cadr (parameters-of b))) '(M H class)))))
			(define state (list 'pair args '(pair M H)))
			(define is (in-tree (name-with "yr_is_" name) state))
			(define eq (state-is b state))
			(define ok (text (as-sets (ok-of b))))
			(define parts-v (text (as-sets (all-of (parts-of b)))))
			(define facts-v (text (as-sets facts)))
			(append (map group-theorem groups)
				(list
					(named (name-with "lk_ok_" name) 'local (list (cdr binders) (cons 'bound (append vs '(set))) '(m "is_set M") '(h "is_set H")) (str (text is) " → " (text facts))
						(cons ':steps
							(append
								(list
									(list 'e (str eq " → vm = M") (list 'lk_memory (set-of-list args) (set-of-list args) 'm 'h))
									(list 'c (str "vm = M → ((" facts-v ") ↔ (" (text facts) "))") '(by congr))
									(list 'p (str ok " → " parts-v) 'Lid)
									(list 'q (str "(" parts-v ") → (" facts-v ")") '(by taut))
									(list 'g0 (str "(" eq " ∧ " ok ") → " (text facts)) '(by taut e c p q)))
								(append
									(let loop ((ws (reverse vs)) (i 1) (inner '()) (last 'g0) (r '()))
										(if (null? ws) (reverse r)
											(let ((inner (cons (car ws) inner)) (g (name-with "g" i)))
												(loop (cdr ws) (+ i 1) inner g
													(cons (list g (str (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" inner) "(" eq " ∧ " ok ") → " (text facts)) (list '!! 'eex (car ws) last)) r)))))
									(list
										(list 'i (str (text is) " → " (is-body b (block-name b) state)) 'Lid)
										(list 'Lsyl (name-with "g" (length vs)) '(Lsyl anr i)))))))
					(named (name-with "lk_" name) 'local (list binders (cons 'bound (append vs '(set))) '(m "is_set M") '(h "is_set H"))
						(str "lc_layer K" run " → " (text (list 'wcel (list 'pair (block-name b) state) 'K)) " → " (text facts))
						(cons ':steps
							(append
								(list (list 'a (str "lc_layer K" run " → " (text (list 'wcel (list 'pair (block-name b) state) 'K)) " → " (text (in-tree 'yr_any state)) " ∨ lc_left " (bln name)) (list 'lk_at (set-of-block name) 'ym_pair_set)))
								(append
									(map (λ (r) (not-block name r)) left)
									(append
										(list
											(list 'f (str "¬ lc_left " (bln name)) (append '(by taut) (append (map (λ (r) (name-with "n" r)) left) (list (list 'lc_left (block-name b))))))
											(list 'o (str (text is) " → " (text facts)) (ilist '!! (name-with "lk_ok_" name) (append vs '(m h)))))
										(append
											(map (λ (g) (list (name-with "s_" (car g)) (group-says g state) (group-name g))) groups)
											(list
												(list 'y (str (text (in-tree 'yr_any state)) " → " (text is)) (append '(by taut) (append (map (λ (g) (name-with "s_" (car g))) groups) (list (in-tree 'yr_any state)))))
												'(by taut a f o y)))))))))))
		(define (known-theorems names) (foldr (λ (n r) (append (known-theorem n) r)) '() names))
		(define F (add-decls F (known-theorems '(sink_const_39 sink_add_106 sink_add_97 sink_add_88 sink_add_83 sink_add_78 sink_exit_26))))
		))
