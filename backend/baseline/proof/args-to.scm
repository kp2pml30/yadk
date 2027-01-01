# Steps and loops of `arguments` as states in `ob_to` for any class `G` that has all states of `ag_in`, and loops with an invariant beside what layer 1 knows
#
#   names                               the blocks of the procedure
#   ag_in, ag_in_BLOCK                  the states of a call of `arguments`, and that those of the block are some of them
#   (to-theorems DECLS NAMES)           for each of NAMES, from `yc_BLOCK` of DECLS: ag_d_BLOCK, what the body does with `k`, all that layer 1 has at its start, and ag_u_BLOCK,
#                                       that the state at the block is in `ob_to` if those at the ends, `to_*`, are
#   (kept-theorems NAME VARYING INV MORE)   for the block NAME, the head of a loop where the parameters VARYING, perhaps with M, change: ag_w_NAME, the class of its states with what
#                                       layer 1 has there and INV, a term with the other classes MORE. ag_l_NAME: such a state is in `ob_to` if its body goes to ag_w_NAME or there.
#                                       ag_a_NAME is for the way back
(define-library (backend baseline proof args-to)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof safe) theorem-of replaced)
		(only (backend baseline proof formulas) add-decls run-names ghost-words)
		(only (backend baseline proof states) name-with name-of theorem all-of parameters-of arguments-of types-of block-name parts-of ok-of set-of)
		(only (backend baseline proof closed) list-proof member-proof set-of-block set-of-list block-of picked)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:)
		(prefix (only (backend baseline proof open-to) F) backend/baseline/proof/open-to:)
		(prefix (only (backend baseline proof regs-fetch) F) backend/baseline/proof/regs-fetch:))
	(export F names to-theorems kept-theorems)
	(begin
		(define F (unit "backend/baseline/proof/args-to"))
		(import-unit F backend/baseline/proof/members:F)
		(import-unit F backend/baseline/proof/open-to:F)
		(import-unit F backend/baseline/proof/regs-fetch:F)
		(define str string-append)
		(define text term->text)
		(define names
			'(arguments out arguments_125 arguments_117 arguments_96 arguments_88 arguments_73 arguments_64 arguments_26 clear_reads arguments_792 gather arguments_233 arguments_226 arguments_195
				sort sort_late keep arguments_352 arguments_695 unkeep loads arguments_470 arguments_463 arguments_450 arguments_444 bring arguments_591 arguments_583 arguments_568 arguments_514 arguments_634))

		# --The states of a call
		(define (bln name) (str "bln_" (symbol->string name)))
		(define in-text
			(str "union_class rl_fetch_in "
				(let loop ((ns names)) (let ((one (str "(yp_in " (bln (car ns)) ")"))) (if (null? (cdr ns)) one (str "(union_class " one " " (loop (cdr ns)) ")"))))))
		(define (into k last?)
			(list 'yz_into_next (let loop ((k k)) (if (= k 0) (if last? 'rl_refl '(yz_always yp_left)) (list 'yz_into_next (loop (- k 1)))))))
		(define F
			(add-decls F
				(list
					(list 'def 'ag_in 'local(def-text 'ag_in '() 'class in-text) #false)
					(lemma 'ag_there 'local '((Q wff) (B A M H G class) (h "Q → yp_in B ⊆ ag_in") (g "ag_in ⊆ G")) "Q → pair B (pair A (pair M H)) ∈ G"
						'(i "T. → pair B (pair A (pair M H)) ∈ yp_in B" (La1i (yp_in_by (ax_mp tru rl_refl))))
						'(s "yp_in B ⊆ ag_in → pair B (pair A (pair M H)) ∈ yp_in B → pair B (pair A (pair M H)) ∈ ag_in" (yp_sub ym_pair_set))
						'(t "ag_in ⊆ G → pair B (pair A (pair M H)) ∈ ag_in → pair B (pair A (pair M H)) ∈ G" (yp_sub ym_pair_set)) '(by taut i s t h g))
					(lemma 'ag_as 'local '((B A M H G class) (x set) (h "pair B (pair A (pair M H)) ∈ G")) "x = pair B (pair A (pair M H)) → x ∈ G"
						'(e "x = pair B (pair A (pair M H)) → pair B (pair A (pair M H)) = x" Teqcom) '(c "pair B (pair A (pair M H)) = x → pair B (pair A (pair M H)) ∈ G → x ∈ G" xElL) '(by taut e c h))
					(lemma 'ag_done 'local '((Q wff) (P L K G E W V X class) (x "is_set X") (h "Q → X ∈ V")) "Q → X ∈ ob_to P L K G E (union_class W V)"
						'(a "V ⊆ ob_to P L K G E (union_class W V)" ob_loop_done) '(Lsyl (ax_mp a (yp_sub x)) h)))))
		(define F
			(add-decls F
				(let ((n (length names)))
					(zip (λ (b k) (lemma (name-with "ag_in_" b) 'local '((Q wff)) (str "Q → yp_in " (bln b) " ⊆ ag_in") (into k (= k (- n 1))))) names (iota 0 1 n)))))

		# --Steps
		(define (types-set xs) (list 'yz_set_from1 (foldr (λ (_ r) (list 'yz_set_cons 'ym_pair_set r)) '(ax_mp pZeroNat yn_number) xs)))
		(define goal-class '(ob_to P L K G E J))
		(define keeps '(keeps "yk_part P L (inter_class K G) K yk_all"))
		(define inside '(inn "ag_in ⊆ G"))
		(define given (list '(has "blb_has P") keeps inside '(links "Q → yw_links P L") '(sets "Q → is_set M ∧ is_set H")))
		(define (names-of b) (map cadr (parameters-of b)))
		(define (state-of b) (list 'pair (block-name b) (list 'pair (arguments-of b) '(pair M H))))
		(define (facts-of b) (all-of (parts-of b)))
		(define (index-of x xs) (let loop ((i 1) (xs xs)) (if (eq? x (car xs)) i (loop (+ i 1) (cdr xs)))))
		# the names of the theorem WALK, apart from those that the one on the step has for another
		(define (classes-of walk but) (filter (λ (x) (not (memq x but))) (vector-ref walk 1)))
		(define (step-theorem decls name)
			(define walk (theorem-of (list-ref (or (find (λ (d) (eq? (cadr d) (name-with "yc_" name))) decls) (error "args-to: no walk of " name)) 3)))
			(define b (block-of name))
			(define xs (parameters-of b))
			(define facts (facts-of b))
			(define args (arguments-of b))
			(define ends (filter (λ (h) (and (eq? (car (cadr h)) 'wi) (eq? (car (caddr (cadr h))) 'wcel))) (vector-ref walk 3)))
			(define alone (if (assq 'alone (vector-ref walk 3)) '((alone "Q → yw_alone L")) '()))
			(define (from-k wanted? what) (let ((p (picked facts wanted?))) (if p (list 'Lsyl p 'k) (error "args-to: what gives " (list name what)))))
			(define (proof-of h)
				(define x (cadr h))
				(define of (and (eq? (car x) 'wi) (caddr x)))
				(cond
					((or (memq (car h) '(has links alone)) (memq h ends)) (car h))
					((eq? (car of) 'yi_env) (list 'yg_env (list-proof xs)))
					((eq? (car of) 'yz_is) (list 'yg_is (member-proof (index-of (list-ref of 4) (names-of b))) (from-k (λ (t) (and (eq? (car t) 'yb_bits) (eq? (caddr t) (list-ref of 4)))) h)))
					(else (from-k (λ (t) (equal? t of)) h))))
			(define (ends-by values) (map (λ (h) (list (car h) (text (replaced (cadr h) values)))) ends))
			(define k (list 'k (text (list 'wi 'Q facts))))
			(define blb (list (name-with "blb_" name)))
			(define bound (append (vector-ref walk 2) '(set)))
			(define (body I) (text (list 'wi 'Q (list 'yi_body 'P 'L I 'E args blb 'M 'H))))
			(list
				(theorem (name-with "ag_d_" name) 'local
					(append (list '(Q wff) (append (classes-of walk '(E)) '(class)) (cons 'bound bound) '(has "blb_has P") '(links "Q → yw_links P L")) (append alone (cons k (ends-by (list (cons 'E args))))))
					(text (list 'wi 'Q (list 'yi_body 'P 'L 'I 'F args blb 'M 'H)))
					(list ':steps (ilist '!! (name-with "yc_" name) (append (vector-ref walk 2) (map proof-of (vector-ref walk 3))))))
				(theorem (name-with "ag_u_" name) 'local
					(append (list '(Q wff) (append (classes-of walk '(I F G)) '(K G J class)) (cons 'bound bound)) (append given (append alone (cons k (ends-by (list (cons 'E args) (cons 'I goal-class) (cons 'F 'E)))))))
					(text (list 'wi 'Q (list 'wcel (state-of b) goal-class)))
					(list ':steps
						(list 'body (body goal-class) (ilist '!! (name-with "ag_d_" name) (append (vector-ref walk 2) (ilist 'has 'links (append (map car alone) (cons 'k (map car ends)))))))
						(list 'at (text (list 'wcel (list 'pr (block-name b) (list 'pr (types-of b) blb)) 'P)) (list 'ax_mp 'has (name-with "blb_at_" name)))
						(list 'ob_to_block (set-of-block name) (set-of-list args) (types-set xs) 'ym_pair_set 'keeps 'at 'links 'sets (list 'ag_there (name-with "ag_in_" name) 'inn) 'body)))))
		(define (to-theorems decls names) (foldr (λ (n r) (append (step-theorem decls n) r)) '() names))

		# --Loops
		(define (kept-theorems name varying inv more)
			(define b (block-of name))
			(define facts (list 'wa (facts-of b) inv))
			(define state (state-of b))
			(define of-set (filter (λ (x) (memq (car x) varying)) set-of))
			(define vs (map (λ (x) (caddr (assq x set-of))) varying))
			(define all (append (names-of b) (cons 'M (cons 'H (append run-names (append (ghost-words name) more))))))
			(define fixed (let loop ((xs all) (r '())) (if (null? xs) (reverse r) (loop (cdr xs) (if (or (memq (car xs) varying) (memq (car xs) r)) r (cons (car xs) r))))))
			(define ok-set (replaced (list 'wa (ok-of b) inv) of-set))
			(define W (ilist (name-with "ag_w_" name) 'L fixed))
			(define subset (str (text (list 'inter_class 'K W)) " ⊆ G"))
			(define there (list 'ob_to 'P 'L 'K 'G 'E (list 'union_class W goal-class)))
			(define (some x) (str (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" vs) "(" (text (list 'wa (list 'wceq x (replaced state of-set)) ok-set)) ")"))
			(define binders (list (cons 'L (append fixed '(class)))))
			(define equations (map (λ (x) (list 'wceq (cdr (assq x of-set)) x)) varying))
			(define all-equal (text (all-of equations)))
			(define context (text (fold (λ (c e) (list 'wa c e)) 'Q equations)))
			(define same (list 'wceq state (replaced state of-set)))
			(define inner (list 'wa same ok-set))
			(define everything (append fixed (append varying '(class))))
			(define k (list 'k (text (list 'wi 'Q facts))))
			(define (is-set x) (list (name-with "s" x) (text (list 'wi 'Q (list 'is_set x))) (if (eq? x 'M) 'm (list 'yg_bits_set (list 'Lsyl (picked facts (λ (t) (and (eq? (car t) 'yb_bits) (eq? (caddr t) x)))) 'k)))))
			(define put (let loop ((xs varying) (q 'Lid)) (if (null? xs) 'in (list '!! 'yg_put (caddr (assq (car xs) set-of)) q (name-with "s" (car xs)) (loop (cdr xs) (list 'Lsyl q 'anl))))))
			(define blb (list (name-with "blb_" name)))
			(define body (list 'yi_body 'P 'L there 'E (replaced (arguments-of b) of-set) blb (replaced 'M of-set) 'H))
			(define S (text (list 'wceq '(cv x) (replaced state of-set))))
			(define (named which) (name-with which name))
			# `exists` over all of VARYING in front of S and what is known, from the step LAST on, for the goal behind it
			(define (out-of last goal)
				(let loop ((ws (reverse vs)) (i 1) (inner '()) (last last) (r '()))
					(if (null? ws) (reverse r)
						(let ((inner (cons (car ws) inner)) (g (name-with "g" i)))
							(loop (cdr ws) (+ i 1) inner g
								(cons (list g (str "(" (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" inner) "(" S " ∧ (" (text ok-set) "))) → " goal) (list '!! 'eex (car ws) last)) r))))))
			(define last-g (name-with "g" (length vs)))
			(define sets-in (list 'sets (text (list 'wi (list 'wa 'Q (replaced facts of-set)) (list 'wa (list 'is_set (replaced 'M of-set)) '(is_set H))))))
			(define body-in (list 'body (text (list 'wi (list 'wa 'Q (replaced facts of-set)) body))))
			(define is-member (str (text (list 'wcel '(cv x) W)) " ↔ " (some '(cv x))))
			(list
				(list 'def (car W) 'local(def-text (car W) (append binders (list (cons 'dummy (cons 'x (append vs '(set)))))) 'class (str "{x | " (some '(cv x)) "}")) #false)
				(theorem (named "ag_is_") 'local (append binders (list '(x set) (cons 'bound (append vs '(set))))) is-member '(:steps (by member)))
				(theorem (named "ag_set_") 'local (append binders (list '(X class) (cons 'bound (append vs '(x set))) '(hx "is_set X"))) (str (some 'X) " → " (text (list 'wcel 'X W)))
					(list ':steps
						(list 'i is-member (ilist '!! (named "ag_is_") vs))
						(list 'c1 (str "x = X → (" (some '(cv x)) " ↔ " (some 'X) ")") '(by congr))
						(list 'c2 (str "x = X → (" (text (list 'wcel '(cv x) W)) " ↔ " (text (list 'wcel 'X W)) ")") '(by congr))
						(list 'z (str "x = X → " (some 'X) " → " (text (list 'wcel 'X W))) '(by taut i c1 c2))
						'(ax_mp hx (!! yi_val0 x z))))
				(theorem (named "ag_of_") 'local (append (list '(Q wff) (cons 'L everything) (cons 'bound (append vs '(x set))) '(m "Q → is_set M") k)) (text (list 'wi 'Q (list 'wcel state W)))
					(cons ':steps
						(append (map is-set varying)
							(list
								(list 'o (text (list 'wi 'Q (list 'wa (ok-of b) inv))) 'k)
								(list 'c (str all-equal " → (" (text ok-set) " ↔ " (text (list 'wa (ok-of b) inv)) ")") '(by congr))
								(list 'y (str all-equal " → " (text (list 'wceq (replaced state of-set) state))) '(by congr))
								(list 'e (str context " → " all-equal) '(by taut))
								(list 'z (str all-equal " → " (text same)) '(opsSym y))
								(list 'in (str context " → " (text inner)) '(by taut e c z o))
								(list 'u (str "Q → " (some state)) put)
								(list 'v (str (some state) " → " (text (list 'wcel state W))) (ilist '!! (named "ag_set_") (append vs '(x ym_pair_set))))
								'(Lsyl v u)))))
				(theorem (named "ag_part_") 'local
					(append (list '(Q wff) (append '(P L K G E J) (append fixed '(class))) (cons 'bound (append vs '(x set)))) (list '(has "blb_has P") '(links "Q → yw_links P L") sets-in body-in))
					(text (list 'wi 'Q (list 'yk_part 'P 'L (list 'inter_class 'K W) there 'E)))
					(let* ((goal (text (list 'yk_state 'P 'L there 'E '(cv x)))) (at (text (list 'wcel (list 'pr (block-name b) (list 'pr (types-of b) blb)) 'P)))
							(m (text (list 'wa (list 'is_set (replaced 'M of-set)) '(is_set H)))))
						(cons ':steps
							(append
								(list
									(list 'n (str "x ∈ " (text (list 'inter_class 'K W)) " ↔ x ∈ K ∧ x ∈ " (text W)) 'in_inter)
									(list 'i is-member (ilist '!! (named "ag_is_") vs))
									(list 'at at (list 'ax_mp 'has (name-with "blb_at_" name)))
									(list 'b (str m " → (yw_links P L ∧ " at ") ∧ " (text body) " → " S " → " goal) (list 'lc_state_by (set-of-block name) (set-of-list (replaced (arguments-of b) of-set)) (types-set (parameters-of b)) 'ym_pair_set))
									(list 'o (str (text ok-set) " → " (text (replaced facts of-set))) 'Lid)
									(list 'g0 (str "(" S " ∧ (" (text ok-set) ")) → Q → " goal) '(by taut at b o links sets body)))
								(append (out-of 'g0 (str "Q → " goal))
									(list
										(list 'r (str "Q → x ∈ " (text (list 'inter_class 'K W)) " → " goal) (list 'by 'taut 'n 'i last-g))
										'(!! yk_part_of x r)))))))
				(theorem (named "ag_inside_") 'local (append (list (append '(K G L) (append fixed '(class))) (cons 'bound (append vs '(x set)))) (list inside)) subset
					(cons ':steps
						(append
							(list
								(list 'n (str "x ∈ " (text (list 'inter_class 'K W)) " ↔ x ∈ K ∧ x ∈ " (text W)) 'in_inter)
								(list 'i is-member (ilist '!! (named "ag_is_") vs))
								(list 't (str "T. → " (text (list 'wcel (replaced state of-set) 'G))) (list 'ag_there (name-with "ag_in_" name) 'inn))
								(list 's (str S " → x ∈ G") '(ag_as (ax_mp tru t)))
								(list 'g0 (str "(" S " ∧ (" (text ok-set) ")) → x ∈ G") '(by taut s)))
							(append (out-of 'g0 "x ∈ G")
								(list (list 'r (str "T. → x ∈ " (text (list 'inter_class 'K W)) " → x ∈ G") (list 'by 'taut 'n 'i last-g)) '(ax_mp tru (!! yk_sub x r)))))))
				(theorem (named "ag_l_") 'local
					(append (list '(Q wff) (append '(P L K G E J) everything) (cons 'bound (append vs '(x set))))
						(list '(has "blb_has P") keeps inside '(links "Q → yw_links P L") sets-in '(m "Q → is_set M") k body-in))
					(text (list 'wi 'Q (list 'wcel state goal-class)))
					(list ':steps
						(list 'p (text (list 'wi 'Q (list 'yk_part 'P 'L (list 'inter_class 'K W) there 'E))) (ilist '!! (named "ag_part_") (append vs '(x has links sets body))))
						(list 'j subset (ilist '!! (named "ag_inside_") (append vs '(x inn))))
						(list 'l (str "yk_part P L (inter_class K G) K yk_all ∧ " subset " → " (text (list 'yk_part 'P 'L (list 'inter_class 'K W) there 'E)) " → " (text W) " ⊆ " (text goal-class)) 'ob_to_loop)
						(list 'i (text (list 'wi 'Q (list 'wcel state W))) (ilist '!! (named "ag_of_") (append vs '(x m k))))
						(list 's (str (text W) " ⊆ " (text goal-class) " → " (text (list 'wcel state W)) " → " (text (list 'wcel state goal-class))) '(yp_sub ym_pair_set))
						'(by taut keeps j p l i s)))
				(theorem (named "ag_a_") 'local
					(list '(Q wff) (append '(P L K G E V) everything) (cons 'bound (append vs '(x set))) '(m "Q → is_set M") k)
					(text (list 'wi 'Q (list 'wcel state (list 'ob_to 'P 'L 'K 'G 'E (list 'union_class W 'V)))))
					(list ':steps
						(list 'i (text (list 'wi 'Q (list 'wcel state W))) (ilist '!! (named "ag_of_") (append vs '(x m k))))
						(list 'a (str (text W) " ⊆ " (text (list 'ob_to 'P 'L 'K 'G 'E (list 'union_class W 'V)))) 'ob_loop_again)
						'(Lsyl (ax_mp a (yp_sub ym_pair_set)) i)))))
		))
