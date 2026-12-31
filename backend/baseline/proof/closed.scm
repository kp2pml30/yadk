# Theorems that a block goes from its states in `yr_I` only to such ones, made from its theorem in safe-*.scm. `whole.scm` has the unit
#
#   (goes-theorems DECLARATION B)     yr_goes_B: `yr_is_B L q (pair y (pair v w)) → yr_does P L J q t y v w`; yr_goes0_B is the same with its bound variables
(define-library (backend baseline proof closed)
	(import (owl toplevel)
		(only (model amd64 mem sem) bkM-nat bkM-suc)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof safe) theorem-of replaced raw-number)
		(only (backend baseline proof formulas) ghost-words run-names state-term)
		(backend baseline proof states))
	(export goes-theorems)
	(begin
		(define str string-append)
		(define text term->text)
		(define all '(yg_all))
		(define links '(wa (yw_links P L) (yw_alone L)))
		(define names (map (λ (b) (cons (name-of b) b)) members))
		(define (block-of name) (cdr (or (assq name names) (error "closed: no block " name))))
		(define (behind-prefix s) (string->symbol (list->string (drop (string->list (symbol->string s)) 4)))) # of `bln_`

		# the list of the parameters XS, (NAME WIDTH) as sets, as names of a body
		(define (list-proof xs) (list 'yg_from1 (foldr (λ (_ r) (list 'yg_cons 'ym_pair_set r)) 'yg_none xs)))
		# that the parameter I, counted from 1, is in it
		(define (member-proof i)
			(define (at n) # behind the first of what is left, N of them
				(if (= n 0) '(yg_first ym_pair_set) (list 'yg_next (bkM-nat (- n 1)) (bkM-suc (- n 1)) 'ym_pair_set (at (- n 1)))))
			(list 'yg_after (bkM-nat (- i 1)) (bkM-suc (- i 1)) 'ym_pair_set (at (- i 1))))
		(define (types-proof xs)
			(list 'yg_types_from1 (foldr (λ (_ r) (list 'yg_types_cons 'ym_pair_set '(La1i set_is_set) r)) '(La1i yg_types_none) xs)))
		(define (types-set-proof xs) (list 'yz_set_from1 (foldr (λ (_ r) (list 'yz_set_cons 'ym_pair_set r)) '(ax_mp pZeroNat yn_number) xs)))

		(define (set-proof t) (if (eq? (car t) 'cv) 'set_is_set 'ym_pair_set))
		(define (list-terms x) (case (car x) ((sxd_from1) (list-terms (cadr x))) ((sxd_cons) (cons (caddr (cadr x)) (list-terms (caddr x)))) (else '())))
		# an end `LHS → pair B (pair ARGS (pair M H)) ∈ I`, or to F
		(define (end-proof x)
			(define left (cadr x))
			(define to (cadr (caddr x)))
			(define last (caddr to))
			(if (equal? (caddr (caddr x)) all) (list 'yg_end (bkM-nat (raw-number (cadr to))))
				(let ((M (cadr (caddr last))) (H (caddr (caddr last))))
					(ilist (name-with "yr_at_" (behind-prefix (car (cadr to)))) (set-proof M) (set-proof H) (append (map (λ (_) 'set_is_set) run-names) '(anr))))))

		# `∃ v ... X`
		(define (existing vs x) (str (foldr (λ (v r) (str "∃ " (symbol->string v) " " r)) "" vs) "(" (text x) ")"))
		(define (goes-theorems d b)
			(define parsed (theorem-of (list-ref d 3)))
			(define vars (variables-of b))
			(define bound (append (sets vars) '(n)))
			(define more (filter (λ (x) (not (eq? x 'n))) (vector-ref parsed 2)))
			(define ok (as-sets (ok-of b)))
			(define R (list 'wa ok links))
			(define E (as-sets (arguments-of b)))
			(define body (list (name-with "blb_" (name-of b))))
			(define values (append (list (cons 'E E) '(I yr_I L J) (cons 'F all) (cons 'Q R)) set-of))
			(define xs (parameters-of b))
			(define parts (map as-sets (parts-of b)))
			(define eq (list 'wceq '(pair (cv y) (pair (cv v) (cv w))) (as-sets (state-pair b))))
			(define does '(yr_does P L J (cv q) (cv t) (cv y) (cv v) (cv w)))
			(define at-block (list 'wceq '(cv q) (block-name b)))
			(define goal (list 'wi at-block does))
			(define goes '(yi_body P L (yr_I L J) (yg_all) (cv y) (cv t) (cv v) (cv w)))
			(define has-block (list 'wcel (list 'pr '(cv q) '(pr (yb_types (cv y)) (cv t))) 'P))
			(define (step name x proof) (list name (text x) proof))
			# the proof of each hypothesis: a list of steps, the name of which is the one of the hypothesis
			(define (proof-of h)
				(define name (string->symbol (string-append "h_" (symbol->string (car h)))))
				(define x (replaced (cadr h) values))
				(define of (and (eq? (car x) 'wi) (caddr x)))
				(cons name
					(cond
						((eq? 'has (car h)) #false)
						((not (equal? (cadr x) R)) (step name x (end-proof x)))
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
			(define goes-stmt (str "yr_is_" (symbol->string (name-of b)) " L q (pair y (pair v w)) → " (text does)))
			(define (goes-named prefix binders proof) (theorem (name-with prefix (name-of b)) 'local (append '((P L J class) (q t y v w set)) (append binders (list (list 'has "blb_has P")))) goes-stmt proof))
			(list
				(goes-named "yr_goes0_" (list (cons 'bound (append all-bound '(set)))) (cons ':steps
					(append
						(list (step 'o (list 'wi ok (all-of parts)) 'Lid))
						(append (filter self (map cdr hyps))
							(append
								(list
									(step 'body (list 'wi R (list 'yi_body 'P 'L '(yr_I L J) all E body '(cv vm) '(cv vh))) (ilist '!! (cadr d) (append (vector-ref parsed 2) (map (λ (h) (if (cdr h) (car h) 'has)) hyps))))
									(step 'types (list 'wi R (list 'wceq (list 'yb_types E) (types-of b))) (types-proof xs))
									(step 'use (list 'wi (list 'wa eq R) (list 'wi '(yi_env P) (list 'wi at-block (list 'wi has-block goes))))
										(list 'yg_use (list 'ax_mp 'has (name-with "blb_at_" (name-of b))) (types-set-proof xs) 'ym_pair_set (types-set-proof xs) 'types 'body))
									(step 'g0 (list 'wi (list 'wa eq ok) goal) '(by taut use (yr_does P L J q t y v w))))
								(append (cdr opened)
									(list
										(list 'is (str "yr_is_" (symbol->string (name-of b)) " L q (pair y (pair v w)) → " (text at-block) " ∧ " (existing (sets vars) (list 'wa eq ok))) 'Lid)
										(list 'by 'taut 'is (car opened)))))))))
				(goes-named "yr_goes_" '() (list ':steps (ilist '!! (name-with "yr_goes0_" (name-of b)) (append all-bound '(has)))))))
))
