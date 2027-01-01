# Theorems that a block goes from its states in `yr_R` only to states of a class, made from its theorem in safe-*.scm or keep-*.scm
#
#   (goes-theorems KIND DECLARATION B)     PREFIX_goes_B: `yr_is_B L RUN q (pair y (pair v w)) → PREMISE → yr_does P L I q t y v w`; PREFIX_goes0_B is the same with its bound variables
#
# KIND is #(PREFIX CLASSES I PREMISE GIVEN END SAME), see `kind-of-state`: PREMISE makes the formula, or #false, for the name of a block, the block, a list of its arguments and a memory;
# GIVEN is the proof of a hypothesis of the theorem of the block NAME, or #false for those that all blocks have, where FROM gives what holds at its start; END is the proof of an end;
# SAME proves `B = C ∧ (X = Y ∧ M = N) → (PREMISE ↔ PREMISE)`. By a theorem, as `by congr` takes variables for the dummies of definitions, and a block has few to spare.
# A KIND for which not each exit will do has EXITS DOES EXIT behind these: the class of the exits, what is `yr_does` with it, and the proof of an exit by its status
# With #true behind them PREMISE gets a trace as its last argument too, and SAME has `B = C ∧ (X = Y ∧ (M = N ∧ H = K))`
(define-library (backend baseline proof closed)
	(import (owl toplevel)
		(only (core form) def-text)
		(only (model amd64 mem sem) bkM-nat bkM-suc)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof safe) theorem-of replaced raw-number)
		(only (backend baseline proof formulas) ghost-words run-names state-term)
		(only (backend baseline proof start-shape) start-base)
		(backend baseline proof states))
	(export goes-theorems state-end joined-goes class-of-tree class-of state-class keeps-theorem kind-of-state run-text end-parts set-of-block set-of-list set-proof
		picked list-proof member-proof list-terms block-of)
	(begin
		(define str string-append)
		(define text term->text)
		(define all '(yg_all))
		(define links '(wa (yw_links P L) (yw_alone L)))
		(define names (map (λ (b) (cons (name-of b) b)) members))
		(define (block-of name) (cdr (or (assq name names) (error "closed: no block " name))))
		(define (behind-prefix s) (string->symbol (list->string (drop (string->list (symbol->string s)) 4)))) # of `bln_`

		# the list of the parameters XS, (NAME WIDTH) as sets, as names of a body
		(define (list-proof xs) (list 'yg_from1 (foldr (λ (_ r) (list 'yg_cons 'yr_pr_set r)) 'yg_none xs)))
		# that the parameter I, counted from 1, is in it
		(define (member-proof i)
			(define (at n) # behind the first of what is left, N of them
				(if (= n 0) '(yg_first yr_pr_set) (list 'yg_next (bkM-nat (- n 1)) (bkM-suc (- n 1)) 'yr_pr_set (at (- n 1)))))
			(list 'yg_after (bkM-nat (- i 1)) (bkM-suc (- i 1)) 'yr_pr_set (at (- i 1))))
		# where A, the only one that is no variable, is a set by the proof A-SET
		(define (types-proof xs A-set)
			(list 'yg_types_from1 (foldr (λ (x r) (list 'yg_types_cons 'ym_pair_set (if (eq? (cadr x) 'A) A-set '(La1i set_is_set)) r)) '(La1i yg_types_none) xs)))
		(define (types-set-proof xs) (list 'yz_set_from1 (foldr (λ (_ r) (list 'yz_set_cons 'ym_pair_set r)) '(ax_mp pZeroNat yn_number) xs)))

		(define (set-proof t) (if (eq? (car t) 'cv) 'set_is_set 'ym_pair_set))
		(define (list-terms x) (case (car x) ((sxd_from1) (list-terms (cadr x))) ((sxd_cons) (cons (caddr (cadr x)) (list-terms (caddr x)))) (else '())))
		# by `yr_pr_set`, as `ym_pair_set` is on `pair`: each use at a `pr` would take 4 of the 55 variables of a theorem
		(define (set-of-list x) (list 'yz_set_from1 (foldr (λ (_ r) (list 'yz_set_cons 'yr_pr_set r)) '(ax_mp pZeroNat yn_number) (list-terms x))))
		(define (set-of-block name) (list 'ax_mp (bkM-nat (number-of-block name)) 'yn_number))
		# an end `LHS → pair B (pair ARGS (pair M H)) ∈ I` as #(LHS B ARGS M H)
		(define (end-parts x)
			(let ((to (cadr (caddr x)))) (vector (cadr x) (behind-prefix (car (cadr to))) (cadr (caddr to)) (cadr (caddr (caddr to))) (caddr (caddr (caddr to))))))
		# the proof `T → X` for the 1st part X of the conjunction T that WANTED? takes, or #false
		(define (picked t wanted?)
			(cond
				((wanted? t) 'Lid)
				((not (eq? (car t) 'wa)) #false)
				((picked (cadr t) wanted?) => (λ (a) (list 'Lsyl a 'anl)))
				((picked (caddr t) wanted?) => (λ (b) (list 'Lsyl b 'anr)))
				(else #false)))

		# the states in `yr_R` again, where a block needs nothing else
		(define (state-end x name)
			(define e (end-parts x))
			(ilist (name-with "yr_at_" (vector-ref e 1)) (set-proof (vector-ref e 3)) (set-proof (vector-ref e 4)) '(anr)))
		(define kind-of-state (vector "yr" '(J) (ilist 'yr_R 'L 'J run-names) (λ (name b args mem) #false) (λ (h name from) #false) state-end #false))
		(define (exits? kind) (> (vector-length kind) 7))
		(define (exits-of kind) (if (exits? kind) (vector-ref kind 7) all))
		(define (does-of kind) (list (if (exits? kind) (vector-ref kind 8) 'yr_does) 'P 'L (vector-ref kind 2) 'q 't 'y 'v 'w))
		(define (traced? kind) (> (vector-length kind) 10))
		(define (premise-at kind name b args mem trace) (if (traced? kind) ((vector-ref kind 3) name b args mem trace) ((vector-ref kind 3) name b args mem)))
		(define (exit-of kind status) (if (exits? kind) ((vector-ref kind 9) status) (list 'yg_end (bkM-nat status))))
		# what is said of a state (q, (y, (v, w))) by theorems with these binders
		(define (goes-binders kind) (list (append '(P L) (append (vector-ref kind 1) (append run-names '(class)))) '(q t y v w set)))
		(define goes-state (ilist 'L (append run-names '((cv q) (pair (cv y) (pair (cv v) (cv w)))))))

		# `∃ v ... X`
		(define (existing vs x) (str (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" vs) "(" (text x) ")"))
		(define (goes-theorems kind d b)
			(define prefix (vector-ref kind 0))
			(define I (vector-ref kind 2))
			(define given (vector-ref kind 4))
			(define end-of (vector-ref kind 5))
			(define parsed (theorem-of (list-ref d 3)))
			(define vars (variables-of b))
			(define bound (append (sets vars) '(n)))
			(define more (filter (λ (x) (not (eq? x 'n))) (vector-ref parsed 2)))
			(define ok (as-sets (ok-of b)))
			(define E (as-sets (arguments-of b)))
			(define premise (premise-at kind (name-of b) (block-name b) E '(cv vm) '(cv vh))) # of the state itself
			(define premise-any (premise-at kind (name-of b) '(cv q) '(cv y) '(cv v) '(cv w)))
			(define R (let ((r (list 'wa ok links))) (if premise (list 'wa r premise) r)))
			(define base (start-base (name-of b))) # what the code calls it
			(define exits (exits-of kind))
			(define body (list (name-with "blb_" base)))
			(define values (append (list (cons 'E E) (cons 'I I) (cons 'F exits) (cons 'Q R)) set-of))
			(define xs (parameters-of b))
			(define parts (map as-sets (parts-of b)))
			(define eq (list 'wceq '(pair (cv y) (pair (cv v) (cv w))) (as-sets (state-pair b))))
			(define does (does-of kind))
			(define wanted (if premise (list 'wi premise-any does) does))
			(define at-block (list 'wceq '(cv q) (block-name b)))
			(define goal (list 'wi at-block wanted))
			(define goes (list 'yi_body 'P 'L I exits '(cv y) '(cv t) '(cv v) '(cv w)))
			(define has-block (list 'wcel (list 'pr '(cv q) '(pr (yb_types (cv y)) (cv t))) 'P))
			(define (step name x proof) (list name (text x) proof))
			# from Q, what `yr_ok_B` says that WANTED? takes
			(define (from-start wanted?) (list 'Lsyl (picked (all-of parts) wanted?) (list 'Lsyl 'o (if premise '(Lsyl anl anl) 'anl))))
			# the proof of each hypothesis: a list of steps, the name of which is the one of the hypothesis
			(define (proof-of h)
				(define name (string->symbol (string-append "h_" (symbol->string (car h)))))
				(define x (replaced (cadr h) values))
				(define of (and (eq? (car x) 'wi) (caddr x)))
				(cons name
					(cond
						((eq? 'has (car h)) #false)
						((not (equal? (cadr x) R)) (step name x (if (equal? (caddr (caddr x)) exits) (exit-of kind (raw-number (cadr (cadr (caddr x))))) (end-of x (name-of b)))))
						((given (car h) (name-of b) from-start) => (λ (proof) (step name x proof)))
						((eq? (car of) 'yi_env) (step name x (list 'yg_env (list-proof xs))))
						((eq? (car of) 'yz_is) (step name x (list 'yg_is (member-proof (raw-number (caddr of))) (list 'by 'taut 'o))))
						((memq (car of) '(yw_links yw_alone)) (step name x '(by taut)))
						(else (step name x '(by taut o))))))
			(define hyps (map proof-of (vector-ref parsed 3)))
			(define opened # without 1 variable after the other
				(let loop ((vs (reverse (sets vars))) (i 1) (inner '()) (last 'g0) (steps '()))
					(if (null? vs) (cons last (reverse steps))
						(let ((name (name-with "g" i)) (inner (cons (car vs) inner)))
							(loop (cdr vs) (+ i 1) inner name (cons (list name (str "(" (existing inner (list 'wa eq ok)) ") → " (text goal)) (list '!! 'eex (car vs) last)) steps))))))
			(define all-bound (append bound more))
			(define state (cons (name-with "yr_is_" (name-of b)) goes-state))
			(define goes-stmt (str (text state) " → " (text wanted)))
			(define (goes-named which binders proof)
				(theorem (name-with (str prefix which) (name-of b)) 'local (append (goes-binders kind) (append binders (list (list 'has "blb_has P")))) goes-stmt proof))
			(list
				(goes-named "_goes0_" (list (cons 'bound (append all-bound '(set)))) (cons ':steps
					(append
						(list (step 'o (list 'wi ok (all-of parts)) 'Lid))
						(append (filter self (map cdr hyps))
							(append
								(list
									(step 'body (list 'wi R (list 'yi_body 'P 'L I exits E body '(cv vm) '(cv vh))) (ilist '!! (cadr d) (append (vector-ref parsed 2) (map (λ (h) (if (cdr h) (car h) 'has)) hyps))))
									(step 'types (list 'wi R (list 'wceq (list 'yb_types E) (types-of b)))
										(types-proof xs (list 'Lsyl 'yn_number (list 'yz_nat (from-start (λ (t) (equal? t (list 'yb_bits (num 64) 'A))))))))
									(step 'use (list 'wi (list 'wa eq R) (list 'wi '(yi_env P) (list 'wi at-block (list 'wi has-block goes))))
										(list 'yg_use (list 'ax_mp 'has (name-with "blb_at_" base)) (types-set-proof xs) 'ym_pair_set (types-set-proof xs) 'types 'body)))
								(append
									(if (not premise) '()
										(list
											(step 'same (list 'wi eq (list 'wa (list 'wceq '(cv y) E) (list 'wa '(wceq (cv v) (cv vm)) '(wceq (cv w) (cv vh))))) (list 'yg_same_state (types-set-proof xs)))
											(list 'there (str (text (list 'wa at-block (list 'wa (list 'wceq '(cv y) E) (if (traced? kind) '(wa (wceq (cv v) (cv vm)) (wceq (cv w) (cv vh))) '(wceq (cv v) (cv vm)))))) " → (("(text premise-any) ") ↔ (" (text premise) "))") (vector-ref kind 6))))
									(cons (step 'g0 (list 'wi (list 'wa eq ok) goal) (append (if premise '(by taut use same there) '(by taut use)) (list does)))
										(append (cdr opened)
											(list
												(list 'is (str (text state) " → " (text at-block) " ∧ " (existing (sets vars) (list 'wa eq ok))) 'Lid)
												(list 'by 'taut 'is (car opened)))))))))))
				(goes-named "_goes_" '() (list ':steps (ilist '!! (name-with (str prefix "_goes0_") (name-of b)) (append all-bound '(has)))))))

		# --Classes of states by a tree
		(define run-text (foldr (λ (x r) (str " " (symbol->string x) r)) "" (cons 'L run-names)))
		# the class D of the states (B, Z) for which TOP holds, a wff with PARAMS in front of them, and D_at: when a state is in it
		(define (class-of D top params)
			(define d (symbol->string D))
			(define t (symbol->string top))
			(define run (list (append params '(class))))
			(define of-params (foldr (λ (x r) (str " " (symbol->string x) r)) "" params))
			(define (in x y) (str "pair " x " " y " ∈ " d of-params))
			(define (at x y) (str t of-params " " x " " y))
			(define (same b y c z) (str "(" (at b y) " ↔ " (at c z) ")"))
			(define binders (list (append params '(B Z class))))
			(list
				(list 'def D 'pub (def-text D (append run '((dummy x y set))) 'class (str "relationClass x y (" (at "x" "y") ")")) #false)
				(theorem (name-with t "_same") 'local (list (append params '(B C Y Z class))) (str "B = C ∧ Y = Z → " (same "B" "Y" "C" "Z")) '(:steps (by congr)))
				(theorem (name-with d "_is0") 'local (append run '((x y set) (bound c d set))) (str (in "x" "y") " ↔ " (at "x" "y"))
					(list ':steps
						(list 'r (str "c = x ∧ d = y → " (same "c" "d" "x" "y")) (name-with t "_same"))
						(list 'k (str "pair x y ∈ relationClass c d (" (at "c" "d") ") ↔ " (at "x" "y")) '(!! ym_rel_class c d r))
						'k))
				(theorem (name-with d "_is") 'local (append run '((x y set))) (str (in "x" "y") " ↔ " (at "x" "y")) (list ':steps (list '!! (name-with d "_is0") 'c 'd)))
				(theorem (name-with d "_at") 'local (append binders '((b "is_set B") (z "is_set Z"))) (str (in "B" "Z") " ↔ " (at "B" "Z"))
					(list ':steps
						(list 'a (str (in "x" "y") " ↔ " (at "x" "y")) (name-with d "_is"))
						(list 'c (str "x = B ∧ y = Z → " (same "x" "y" "B" "Z")) (name-with t "_same"))
						(list 'd (str "x = B ∧ y = Z → (" (in "x" "y") " ↔ " (in "B" "Z") ")") '(by congr))
						(list 'k1 (str "x = B → y = Z → (" (in "B" "Z") " ↔ " (at "B" "Z") ")") '(by taut a c d))
						(list 'k2 (str "y = Z → (" (in "B" "Z") " ↔ " (at "B" "Z") ")") '(ax_mp b (!! yi_val0 x k1)))
						'(ax_mp z (!! yi_val0 y k2))))))
		(define (class-of-tree D top) (class-of D top (cons 'L run-names)))
		# the class NAME of the states (b, (a, (m, h))) where (GOOD b a m h) holds, a formula with ARGS, with NAME_at: when a state is in it, NAME_on for one of sets, and NAME_in
		(define (state-class name args good)
			(define (named s) (name-with (str (symbol->string name) "_") s))
			(define C (text (cons name args)))
			(define classes (append args '(class)))
			(define (z b a m h) (str "pair " b " (pair " a " (pair " m " " h "))"))
			(define (all vs x) (foldr (λ (v r) (str "∀ " v " " r)) x vs))
			(define (is x b a m h) (str x " ∈ " C " ↔ " (all (list b a m h) (str "(" x " = " (z b a m h) " → " (good b a m h) ")"))))
			(define sets-of '((b "is_set B") (x "is_set X") (n "is_set N") (h "is_set H")))
			(define at-statement (str (z "B" "X" "N" "H") " ∈ " C " ↔ " (good "B" "X" "N" "H")))
			(define z1 (z "b" "a" "m" "h"))
			(define z2 (z "c" "e" "n" "k"))
			(define zq (z "q" "y" "v" "w"))
			(define same (str "(" (z "B" "X" "N" "H") " ∈ " C " ↔ " (good "B" "X" "N" "H") ")"))
			(define x-in (str "(x ∈ " C " ↔ " z1 " ∈ " C ")"))
			(list
				(list 'def name 'pub (def-text name (list classes '(dummy p b a m h set)) 'class (str "{p | " (all '("b" "a" "m" "h") (str "(p = " z1 " → " (good "b" "a" "m" "h") ")")) "}")) #false)
				(theorem (named 'is) 'local (list classes '(x set) '(bound b a m h set)) (is "x" "b" "a" "m" "h") '(:steps (by member)))
				(theorem (named 'to) 'local (list classes '(bound x b a m h set)) (str z1 " ∈ " C " → " (good "b" "a" "m" "h"))
					(list ':steps
						(list 'i (is "x" "b" "a" "m" "h") (list '!! (named 'is) 'b 'a 'm 'h))
						(list 'e (str (all '("b" "a" "m" "h") (str "(x = " z1 " → " (good "b" "a" "m" "h") ")")) " → x = " z1 " → " (good "b" "a" "m" "h")) '(Lsyl (!! eal h) (Lsyl (!! eal m) (Lsyl (!! eal a) (!! eal b)))))
						(list 'c (str "x = " z1 " → " x-in) '(by congr))
						(list 'j (str "x = " z1 " → " z1 " ∈ " C " → " (good "b" "a" "m" "h")) '(by taut i e c))
						'(ax_mp ym_pair_set (!! eex x j))))
				(theorem (named 'of) 'local (list classes '(bound x b a m h c e n k set)) (str (good "b" "a" "m" "h") " → " z1 " ∈ " C)
					(list ':steps
						(list 'i (is "x" "c" "e" "n" "k") (list '!! (named 'is) 'c 'e 'n 'k))
						(list 'p (str z1 " = " z2 " → b = c ∧ (a = e ∧ (m = n ∧ h = k))") '(by cases))
						(list 'g (str "b = c ∧ (a = e ∧ (m = n ∧ h = k)) → (" (good "b" "a" "m" "h") " ↔ " (good "c" "e" "n" "k") ")") '(by congr))
						(list 't (str "x = " z1 " → x = " z2 " → " z1 " = " z2) '(exp (mEqTrd (opsSym anl) anr)))
						(list 'q (str (good "b" "a" "m" "h") " ∧ x = " z1 " → x = " z2 " → " (good "c" "e" "n" "k")) '(by taut p g t))
						(list 'r (str (good "b" "a" "m" "h") " ∧ x = " z1 " → " (all '("c" "e" "n" "k") (str "(x = " z2 " → " (good "c" "e" "n" "k") ")"))) '(!! iald c (!! iald e (!! iald n (!! iald k q)))))
						(list 'd (str "x = " z1 " → " x-in) '(by congr))
						(list 'j (str "x = " z1 " → " (good "b" "a" "m" "h") " → " z1 " ∈ " C) '(by taut i r d))
						'(ax_mp ym_pair_set (!! eex x j))))
				(theorem (named 'at0) 'local
					(list (append args '(B X N H class)) '(bound q y v w x c e n k set) '(hb "is_set B") '(hx "is_set X") '(hn "is_set N") '(hh "is_set H")) at-statement
					(list ':steps
						(list 'f (str zq " ∈ " C " → " (good "q" "y" "v" "w")) (list '!! (named 'to) 'x))
						(list 'b (str (good "q" "y" "v" "w") " → " zq " ∈ " C) (list '!! (named 'of) 'x 'q 'y 'v 'w 'c 'e 'n 'k))
						(list 's (str "q = B ∧ (y = X ∧ (v = N ∧ w = H)) → (" zq " ∈ " C " ↔ " (z "B" "X" "N" "H") " ∈ " C ")") '(by congr))
						(list 'g (str "q = B ∧ (y = X ∧ (v = N ∧ w = H)) → (" (good "q" "y" "v" "w") " ↔ " (good "B" "X" "N" "H") ")") '(by congr))
						(list 'k1 (str "q = B → y = X → v = N → w = H → " same) '(by taut f b s g))
						(list 'k2 (str "y = X → v = N → w = H → " same) '(ax_mp hb (!! yi_val0 q k1)))
						(list 'k3 (str "v = N → w = H → " same) '(ax_mp hx (!! yi_val0 y k2)))
						(list 'k4 (str "w = H → " same) '(ax_mp hn (!! yi_val0 v k3)))
						'(ax_mp hh (!! yi_val0 w k4))))
				(theorem (named 'at) 'pub (cons (append args '(B X N H class)) sets-of) at-statement (list ':steps (list '!! (named 'at0) 'q 'y 'v 'w 'p 'c 'e 's 'k 'b 'x 'n 'h)))
				(theorem (named 'on) 'local (list classes '(q y v w set)) (str zq " ∈ " C " → " (good "q" "y" "v" "w"))
					(list ':steps (list 'a (str zq " ∈ " C " ↔ " (good "q" "y" "v" "w")) (list (named 'at) 'set_is_set 'set_is_set 'set_is_set 'set_is_set)) '(by taut a)))
				(theorem (named 'in) 'local (append (list '(Q wff) (append args '(B X N H class))) (append sets-of (list (list 'g (str "Q → " (good "B" "X" "N" "H")))))) (str "Q → " (z "B" "X" "N" "H") " ∈ " C)
					(list ':steps (list 'a at-statement (list (named 'at) 'b 'x 'n 'h)) '(by taut a g)))))
		# NAME: from the states of D, the class of TOP, that are in all of CONDITIONS too, the blocks go to the class of KIND, by the theorems of `goes-theorems`. A condition is
		# (CLASS THEOREM FORMULA): what the theorem says of a state in it; all of the formulas, and GIVEN, further hypotheses, give the premise
		(define (keeps-theorem name kind D top conditions given)
			(define I (vector-ref kind 2))
			(define premise (premise-at kind #false '(cv q) '(cv y) '(cv v) '(cv w)))
			(define has '((has "blb_has P") (links "yw_links P L ∧ yw_alone L")))
			(define z "pair q (pair y (pair v w))")
			(define base (str "(" (symbol->string D) run-text ")"))
			(define (all-in cs) (foldr (λ (c r) (if r (str "(inter_class " c " " r ")") c)) #false cs))
			(define source (all-in (cons base (map car conditions))))
			(define does (text (does-of kind)))
			(define tree (text (cons top goes-state)))
			(define goes (text (list 'yi_body 'P 'L I (exits-of kind) '(cv y) '(cv t) '(cv v) '(cv w))))
			(define statement (str "yk_safe P L " source " (" (text I) ") " (text (exits-of kind))))
			(define block "pr q (pr (yb_types y) t) ∈ P")
			(define parts # that a state of the source is in each class: steps, whose names are at the front
				(let loop ((cs conditions) (whole source) (first base) (i 1) (steps '()))
					(if (null? cs) steps
						(let ((c (car cs)) (rest (all-in (map car cs))))
							(loop (cdr cs) rest (car c) (+ i 1)
								(ilist (list (name-with "i" i) (str z " ∈ " whole " → " z " ∈ " first " ∧ " z " ∈ " rest) '(yk_out_both ym_pair_set))
									(list (name-with "c" i) (str z " ∈ " (car c) " → " (caddr c)) (cadr c)) steps))))))
			(define binders (goes-binders kind))
			(define classes (list (car binders)))
			(define name0 (name-with (symbol->string name) "0"))
			(list
				(theorem name0 'local (append classes (cons '(bound q t y v w c k g set) (append has given))) statement
					(cons ':steps
						(ilist
							'(one "yw_links P L → (yi_env P ∧ yi_env L) ∧ ∀ c ∀ k (pr c k ∈ P → ∃ g (yb_bits u40 g ∧ pr c g ∈ L))" Lid)
							(list 'a (str tree " → " (if premise (str "(" (text premise) ") → ") "") does) (list (name-with (str (vector-ref kind 0) "_goes_") top) 'has))
							(list 'i (str z " ∈ " base " ↔ " tree) (list (name-with (symbol->string D) "_at") 'set_is_set 'ym_pair_set))
							(list 'd (str does " → yi_env P ∧ (yw_links P L ∧ yw_alone L) → " block " → " goes) 'Lid)
							(append parts
								(list
									(list 'b (str block " ∧ " z " ∈ " source " → " goes) (append '(by taut a i d one links) (append (map car parts) (map car given))))
									'(!! ax_gen q (!! ax_gen t (!! ax_gen y (!! ax_gen v (!! ax_gen w b))))))))))
				(theorem name 'pub (append classes (append has given)) statement (list ':steps (append (list '!! name0 'q 't 'y 'v 'w 'c 'k 'g 'has 'links) (map car given))))))
		# the theorems of `goes-theorems` for a tree as 1
		(define (joined-goes kind top groups)
			(define I (vector-ref kind 2))
			(define premise (premise-at kind #false '(cv q) '(cv y) '(cv v) '(cv w)))
			(define does (does-of kind))
			(joined-up (name-with (vector-ref kind 0) "_goes") (append (goes-binders kind) '((has "blb_has P"))) '(has) goes-state (if premise (str "(" (text premise) ") → " (text does)) (text does)) top groups))
))
