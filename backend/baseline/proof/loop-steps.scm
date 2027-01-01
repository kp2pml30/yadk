# Steps of the run as states in `ob_to`, from `yc_BLOCK`
#
#   (step-theorems DECLS NAMES)     for each of NAMES yd_BLOCK, what the body does with `k`, all that layer 1 has at its start in the form in which the ends have it, and yu_BLOCK,
#                                   that the state at the block is in `ob_to` if those at the ends, `to_*`, are. Words of a record, of which layer 1 knows nothing, are premises too
#   (loop-theorems NAME VARYING)    for the block NAME, the head of a loop where the parameters VARYING, perhaps with M, change: lc_at_NAME, the class of its states with what layer 1
#                                   has there, yl_NAME, that such a state is in `ob_to` if its body goes to `lc_at_NAME` or there, and yl_NAME_again for the way back
#   (state-text NAME ARGS M)        the state of the block NAME with the trace H, where ARGS and M are texts; (facts-text NAME ARGS M) is what layer 1 has there
(define-library (backend baseline proof loop-steps)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof safe) theorem-of replaced)
		(only (backend baseline proof formulas) add-decls run-names)
		(only (backend baseline proof states) name-with name-of theorem all-of parameters-of arguments-of types-of block-name parts-of ok-of set-of)
		(only (backend baseline proof closed) list-proof member-proof set-of-block set-of-list block-of picked)
		(only (backend baseline proof loop-walks) way-blocks row-blocks)
		(only (backend baseline proof loop-inside) keeps-K to-K)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:)
		(prefix (only (backend baseline proof loop-inside) F) backend/baseline/proof/loop-inside:)
		(prefix (only (backend baseline proof loop-walks) F) backend/baseline/proof/loop-walks:))
	(export F step-theorems loop-theorems state-text facts-text run-text)
	(begin
		(define F (unit "backend/baseline/proof/loop-steps"))
		(import-unit F backend/baseline/proof/members:F)
		(import-unit F backend/baseline/proof/loop-inside:F)
		(import-unit F backend/baseline/proof/loop-walks:F)
		(define str string-append)
		(define text term->text)
		(define run-text (foldr (λ (x r) (str " " (symbol->string x) r)) "" run-names))
		(define (types-set xs) (list 'yz_set_from1 (foldr (λ (_ r) (list 'yz_set_cons 'ym_pair_set r)) '(ax_mp pZeroNat yn_number) xs)))
		(define goal-class to-K)
		(define (goes-to j) (append '(ob_to P L K (ob_K A Out End) E) (list j)))
		(define given (ilist '(has "blb_has P") keeps-K '((links "Q → yw_links P L") (sets "Q → is_set M ∧ is_set H"))))

		(define (names-of b) (map cadr (parameters-of b)))
		(define (state-of b) (list 'pair (block-name b) (list 'pair (arguments-of b) '(pair M H))))
		(define (facts-of b) (all-of (parts-of b)))
		# texts as names of terms: a name of 1 word that `term->text` leaves as it is
		(define (with-args b args mem t) (text (replaced t (cons (cons 'M (string->symbol mem)) (zip (λ (x a) (cons x (string->symbol a))) (names-of b) args)))))
		(define (state-text name args mem) (let ((b (block-of name))) (with-args b args mem (state-of b))))
		(define (facts-text name args mem) (let ((b (block-of name))) (with-args b args mem (facts-of b))))

		(define (index-of x xs) (let loop ((i 1) (xs xs)) (if (eq? x (car xs)) i (loop (+ i 1) (cdr xs)))))
		# the names of the theorem WALK, apart from those that the one on the step has for another
		(define (classes-of walk but) (filter (λ (x) (not (memq x but))) (vector-ref walk 1)))
		(define (step-theorem decls name)
			(define walk (theorem-of (list-ref (or (find (λ (d) (eq? (cadr d) (name-with "yc_" name))) decls) (error "loop-steps: no walk of " name)) 3)))
			(define b (block-of name))
			(define xs (parameters-of b))
			(define facts (facts-of b))
			(define args (arguments-of b))
			(define (is-end? of) (eq? (car of) 'wcel))
			(define (is-open? of) (not (or (memq (car of) '(yi_env yz_is)) (picked facts (λ (t) (equal? t of))))))
			# where it goes, and what it wants that layer 1 doesn't have: premises of the step too
			(define ends (filter (λ (h) (let ((x (cadr h))) (and (not (eq? (car h) 'links)) (eq? (car x) 'wi) (or (is-end? (caddr x)) (is-open? (caddr x)))))) (vector-ref walk 3)))
			(define (from-k wanted? what) (let ((p (picked facts wanted?))) (if p (list 'Lsyl p 'k) (error "loop-steps: what gives " (list name what)))))
			(define (proof-of h)
				(define x (cadr h))
				(define of (and (eq? (car x) 'wi) (caddr x)))
				(cond
					((or (memq (car h) '(has links)) (memq h ends)) (car h))
					((eq? (car of) 'yi_env) (list 'yg_env (list-proof xs)))
					((eq? (car of) 'yz_is) (list 'yg_is (member-proof (index-of (list-ref of 4) (names-of b))) (from-k (λ (t) (and (eq? (car t) 'yb_bits) (eq? (caddr t) (list-ref of 4)))) h)))
					(else (from-k (λ (t) (equal? t of)) h))))
			(define (ends-by values) (map (λ (h) (list (car h) (text (replaced (cadr h) values)))) ends))
			(define k (list 'k (text (list 'wi 'Q facts))))
			(define blb (list (name-with "blb_" name)))
			(define bound (append (vector-ref walk 2) '(set)))
			(define (body I) (text (list 'wi 'Q (list 'yi_body 'P 'L I 'E args blb 'M 'H))))
			(list
				(theorem (name-with "yd_" name) 'local
					(append (list '(Q wff) (append (classes-of walk '(E)) '(class)) (cons 'bound bound) '(has "blb_has P") '(links "Q → yw_links P L") k) (ends-by (list (cons 'E args))))
					(text (list 'wi 'Q (list 'yi_body 'P 'L 'I 'F args blb 'M 'H)))
					(list ':steps (ilist '!! (name-with "yc_" name) (append (vector-ref walk 2) (map proof-of (vector-ref walk 3))))))
				(theorem (name-with "yu_" name) 'local
					(append (list '(Q wff) (append (classes-of walk '(I F K J A Out End)) '(K J A Out End class)) (cons 'bound bound)) (append given (cons k (ends-by (list (cons 'E args) (cons 'I goal-class) (cons 'F 'E))))))
					(text (list 'wi 'Q (list 'wcel (state-of b) goal-class)))
					(list ':steps
						(list 'body (body goal-class) (ilist '!! (name-with "yd_" name) (append (vector-ref walk 2) (ilist 'has 'links 'k (map car ends)))))
						(list 'at (text (list 'wcel (list 'pr (block-name b) (list 'pr (types-of b) blb)) 'P)) (list 'ax_mp 'has (name-with "blb_at_" name)))
						(list 'ob_to_block (set-of-block name) (set-of-list args) (types-set xs) 'ym_pair_set 'keeps 'at 'links 'sets (list 'lc_there (name-with "lg_" name)) 'body)))))
		(define (step-theorems decls names) (foldr (λ (n r) (append (step-theorem decls n) r)) '() names))

		# --Loops
		(define (loop-theorems name varying)
			(define b (block-of name))
			(define facts (facts-of b))
			(define state (state-of b))
			(define of-set (filter (λ (x) (memq (car x) varying)) set-of))
			(define vs (map (λ (x) (caddr (assq x set-of))) varying))
			(define all (append (names-of b) (cons 'M (cons 'H run-names))))
			(define fixed (let loop ((xs all) (r '())) (if (null? xs) (reverse r) (loop (cdr xs) (if (or (memq (car xs) varying) (memq (car xs) r)) r (cons (car xs) r))))))
			(define ok (ok-of b)) # FACTS by its name
			(define ok-set (replaced ok of-set))
			(define W (ilist (name-with "lc_at_" name) 'L fixed))
			(define there (list 'union_class W goal-class))
			(define (some x) (str (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" vs) "(" (text (list 'wa (list 'wceq x (replaced state of-set)) ok-set)) ")"))
			(define binders (list (cons 'L (append fixed '(class)))))
			(define equations (map (λ (x) (list 'wceq (cdr (assq x of-set)) x)) varying))
			(define all-equal (text (all-of equations)))
			(define context (text (fold (λ (c e) (list 'wa c e)) 'Q equations)))
			(define same (list 'wceq state (replaced state of-set)))
			(define inner (list 'wa same ok-set))
			(define inner-x (list 'wa (list 'wceq '(cv x) (replaced state of-set)) ok-set))
			(define everything (append fixed (append varying '(class))))
			(define k (list 'k (text (list 'wi 'Q facts))))
			(define (is-set x) (list (name-with "s" x) (text (list 'wi 'Q (list 'is_set x))) (if (eq? x 'M) 'm (list 'yg_bits_set (list 'Lsyl (picked facts (λ (t) (and (eq? (car t) 'yb_bits) (eq? (caddr t) x)))) 'k)))))
			(define put (let loop ((xs varying) (q 'Lid)) (if (null? xs) 'in (list '!! 'yg_put (caddr (assq (car xs) set-of)) q (name-with "s" (car xs)) (loop (cdr xs) (list 'Lsyl q 'anl))))))
			(define blb (list (name-with "blb_" name)))
			(define body (list 'yi_body 'P 'L (goes-to there) 'E (replaced (arguments-of b) of-set) blb (replaced 'M of-set) 'H))
			(define (named which) (name-with which name))
			(list
				(list 'def (car W) 'pub (def-text (car W) (append binders (list (cons 'dummy (cons 'x (append vs '(set)))))) 'class (str "{x | " (some '(cv x)) "}")) #false)
				(theorem (named "yl_is_") 'local (append binders (list '(x set) (cons 'bound (append vs '(set))))) (str (text (list 'wcel '(cv x) W)) " ↔ " (some '(cv x))) '(:steps (by member)))
				(theorem (named "yl_set_") 'local (append binders (list '(X class) (cons 'bound (append vs '(x set))) '(hx "is_set X"))) (str (some 'X) " → " (text (list 'wcel 'X W)))
					(list ':steps
						(list 'i (str (text (list 'wcel '(cv x) W)) " ↔ " (some '(cv x))) (ilist '!! (named "yl_is_") vs))
						(list 'c1 (str "x = X → (" (some '(cv x)) " ↔ " (some 'X) ")") '(by congr))
						(list 'c2 (str "x = X → (" (text (list 'wcel '(cv x) W)) " ↔ " (text (list 'wcel 'X W)) ")") '(by congr))
						(list 'z (str "x = X → " (some 'X) " → " (text (list 'wcel 'X W))) '(by taut i c1 c2))
						'(ax_mp hx (!! yi_val0 x z))))
				(theorem (named "yl_in_") 'local (append (list '(Q wff) (cons 'L everything) (cons 'bound (append vs '(x set))) '(m "Q → is_set M") k)) (text (list 'wi 'Q (list 'wcel state W)))
					(cons ':steps
						(append (map is-set varying)
							(list
								(list 'o (text (list 'wi 'Q ok)) 'k)
								(list 'c (str all-equal " → (" (text ok-set) " ↔ " (text ok) ")") '(by congr))
								(list 'y (str all-equal " → " (text (list 'wceq (replaced state of-set) state))) '(by congr))
								(list 'e (str context " → " all-equal) '(by taut))
								(list 'z (str all-equal " → " (text same)) '(opsSym y))
								(list 'in (str context " → " (text inner)) '(by taut e c z o))
								(list 'u (str "Q → " (some state)) put)
								(list 'v (str (some state) " → " (text (list 'wcel state W))) (ilist '!! (named "yl_set_") (append vs '(x ym_pair_set))))
								'(Lsyl v u)))))
				(theorem (named "yl_part_") 'local
					(append (list '(Q wff) (append '(P L K E J) (append fixed '(class))) (cons 'bound (append vs '(x set))))
						(list '(has "blb_has P") '(links "Q → yw_links P L") (list 'sets (text (list 'wi (list 'wa 'Q (replaced facts of-set)) (list 'wa (list 'is_set (replaced 'M of-set)) '(is_set H))))) (list 'body (text (list 'wi (list 'wa 'Q (replaced facts of-set)) body)))))
					(text (list 'wi 'Q (list 'yk_part 'P 'L (list 'inter_class 'K W) (goes-to there) 'E)))
					(let* ((S (text (list 'wceq '(cv x) (replaced state of-set)))) (V (goes-to there)) (goal (text (list 'yk_state 'P 'L V 'E '(cv x)))) (at (text (list 'wcel (list 'pr (block-name b) (list 'pr (types-of b) blb)) 'P)))
							(m (text (list 'wa (list 'is_set (replaced 'M of-set)) '(is_set H)))))
						(cons ':steps
							(append
								(list
									(list 'n (str "x ∈ " (text (list 'inter_class 'K W)) " ↔ x ∈ K ∧ x ∈ " (text W)) 'in_inter)
									(list 'i (str (text (list 'wcel '(cv x) W)) " ↔ " (some '(cv x))) (ilist '!! (named "yl_is_") vs))
									(list 'at at (list 'ax_mp 'has (name-with "blb_at_" name)))
									(list 'b (str m " → (yw_links P L ∧ " at ") ∧ " (text body) " → " S " → " goal) (list 'lc_state_by (set-of-block name) (set-of-list (replaced (arguments-of b) of-set)) (types-set (parameters-of b)) 'ym_pair_set))
									(list 'o (str (text ok-set) " → " (text (replaced facts of-set))) 'Lid)
									(list 'g0 (str "(" S " ∧ " (text ok-set) ") → Q → " goal) '(by taut at b o links sets body)))
								(append
									(let loop ((ws (reverse vs)) (i 1) (inner '()) (last 'g0) (r '()))
										(if (null? ws) (reverse r)
											(let ((inner (cons (car ws) inner)) (g (name-with "g" i)))
												(loop (cdr ws) (+ i 1) inner g
													(cons (list g (str "(" (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" inner) "(" S " ∧ " (text ok-set) ")) → Q → " goal) (list '!! 'eex (car ws) last)) r)))))
									(list
										(list 'r (str "Q → x ∈ " (text (list 'inter_class 'K W)) " → " goal) (list 'by 'taut 'n 'i (name-with "g" (length vs))))
										'(!! yk_part_of x r)))))))
				# the states at its head are in `ob_K`
				(theorem (named "yl_there_") 'local (append (list (append '(L K) (append fixed '(class))) (cons 'bound (append vs '(x set))))) (str (text (list 'inter_class 'K W)) " ⊆ (ob_K A Out End)")
					(cons ':steps
						(let loop ((ws (reverse vs)) (i 1) (inner '()) (last 'g0)
								(r (list (list 'g0 (str (text inner-x) " → x ∈ (ob_K A Out End)") '(Lsyl at anl)) (list 'at (str (text (list 'wceq '(cv x) (replaced state of-set))) " → x ∈ (ob_K A Out End)") (list 'lc_there_as (named "lg_")))
									(list 'i (str (text (list 'wcel '(cv x) W)) " ↔ " (some '(cv x))) (ilist '!! (named "yl_is_") vs)))))
							(if (null? ws)
								(reverse (ilist '(!! lc_loop_there x h) (list 'h (str (text (list 'wcel '(cv x) W)) " → x ∈ (ob_K A Out End)") (list 'by 'taut 'i last)) r))
								(let ((inner (cons (car ws) inner)) (g (name-with "g" i)))
									(loop (cdr ws) (+ i 1) inner g
										(cons (list g (str "(" (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" inner) "(" (text inner-x) ")) → x ∈ (ob_K A Out End)") (list '!! 'eex (car ws) last)) r)))))))
				(theorem (named "yl_") 'local
					(append (list '(Q wff) (append '(P L K E J) everything) (cons 'bound (append vs '(x set))))
						(list '(has "blb_has P") keeps-K '(links "Q → yw_links P L") (list 'sets (text (list 'wi (list 'wa 'Q (replaced facts of-set)) (list 'wa (list 'is_set (replaced 'M of-set)) '(is_set H)))))
							'(m "Q → is_set M") k (list 'body (text (list 'wi (list 'wa 'Q (replaced facts of-set)) body)))))
					(text (list 'wi 'Q (list 'wcel state goal-class)))
					(list ':steps
						(list 'p (text (list 'wi 'Q (list 'yk_part 'P 'L (list 'inter_class 'K W) (goes-to there) 'E))) (ilist '!! (named "yl_part_") (append vs '(x has links sets body))))
						(list 'in (str (text (list 'inter_class 'K W)) " ⊆ (ob_K A Out End)") (ilist '!! (named "yl_there_") (append vs '(x))))
						(list 'l (str (cadr keeps-K) " ∧ " (text (list 'inter_class 'K W)) " ⊆ (ob_K A Out End) → " (text (list 'yk_part 'P 'L (list 'inter_class 'K W) (goes-to there) 'E)) " → " (text W) " ⊆ " (text goal-class)) 'ob_to_loop)
						(list 'i (text (list 'wi 'Q (list 'wcel state W))) (ilist '!! (named "yl_in_") (append vs '(x m k))))
						(list 's (str (text W) " ⊆ " (text goal-class) " → " (text (list 'wcel state W)) " → " (text (list 'wcel state goal-class))) '(yp_sub ym_pair_set))
						'(by taut keeps in p l i s)))
				(theorem (name-with (str "yl_" (symbol->string name)) "_again") 'local
					(list '(Q wff) (append '(P L K E V) everything) (cons 'bound (append vs '(x set))) '(m "Q → is_set M") k)
					(text (list 'wi 'Q (list 'wcel state (goes-to (list 'union_class W 'V)))))
					(list ':steps
						(list 'i (text (list 'wi 'Q (list 'wcel state W))) (ilist '!! (named "yl_in_") (append vs '(x m k))))
						(list 'a (str (text W) " ⊆ " (text (goes-to (list 'union_class W 'V)))) 'ob_loop_again)
						'(Lsyl (ax_mp a (yp_sub ym_pair_set)) i)))))

		# from the loop to what is done already
		(define F
			(add-decls F
				(list
					(theorem 'yl_done 'local '((Q wff) (P L K G E W V X class) (x "is_set X") (h "Q → X ∈ V")) "Q → X ∈ ob_to P L K G E (union_class W V)"
						'(:steps (a "V ⊆ ob_to P L K G E (union_class W V)" ob_loop_done) (Lsyl (ax_mp a (yp_sub x)) h))))))
		(define F
			(add-decls F
				(step-theorems (get backend/baseline/proof/loop-walks:F 'decls '()) (append way-blocks row-blocks))))
		(define F (add-decls F (foldr (λ (l r) (append (loop-theorems (car l) (cdr l)) r)) '() '((unused X1 X2) (types X1) (digits X1 X2 X3 M)))))
		))
