# Theorems that a state at a block is in `lc_to`, from `yc_BLOCK`
#
#   (step-theorems DECLS NAMES)     yu_BLOCK for each of NAMES: with `k`, what layer 1 has at its start in the form in which the ends have it, and `to_*`, the ends in `lc_to`
#   (state-text NAME ARGS M)        such a state of the block NAME with the trace H, where ARGS and M are texts; (facts-text NAME ARGS M) is what layer 1 has there
(define-library (backend baseline proof loop-steps)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof safe) theorem-of replaced)
		(only (backend baseline proof formulas) add-decls run-names)
		(only (backend baseline proof states) name-with name-of theorem all-of parameters-of arguments-of types-of block-name parts-of)
		(only (backend baseline proof closed) list-proof member-proof set-of-block set-of-list block-of picked)
		(prefix (only (backend baseline proof members) F) backend/baseline/proof/members:)
		(prefix (only (backend baseline proof loop-to) F) backend/baseline/proof/loop-to:)
		(prefix (only (backend baseline proof loop-walks) F) backend/baseline/proof/loop-walks:))
	(export F step-theorems state-text facts-text run-text)
	(begin
		(define F (unit "backend/baseline/proof/loop-steps"))
		(import-unit F backend/baseline/proof/members:F)
		(import-unit F backend/baseline/proof/loop-to:F)
		(import-unit F backend/baseline/proof/loop-walks:F)
		(define str string-append)
		(define text term->text)
		(define run-text (foldr (λ (x r) (str " " (symbol->string x) r)) "" run-names))
		(define types-set (λ (xs) (list 'yz_set_from1 (foldr (λ (_ r) (list 'yz_set_cons 'ym_pair_set r)) '(ax_mp pZeroNat yn_number) xs))))
		(define goal-class '(lc_to P L K E J))

		(define (names-of b) (map cadr (parameters-of b)))
		(define (with-args b args mem t) (replaced t (cons (cons 'M mem) (map cons (names-of b) args))))
		# the facts without `yi_memory M`
		(define (facts-of b) (all-of (cdr (parts-of b))))
		# texts as names of terms: a name of 1 word that `term->text` leaves as it is
		(define (as-term s) (string->symbol s))
		(define (state-text name args mem)
			(define b (block-of name))
			(text (with-args b (map as-term args) (as-term mem) (list 'pair (block-name b) (list 'pair (arguments-of b) '(pair M H))))))
		(define (facts-text name args mem)
			(define b (block-of name))
			(text (with-args b (map as-term args) (as-term mem) (facts-of b))))

		(define (index-of x xs) (let loop ((i 1) (xs xs)) (if (eq? x (car xs)) i (loop (+ i 1) (cdr xs)))))
		(define (step-theorem decls name)
			(define walk (theorem-of (list-ref (or (find (λ (d) (eq? (cadr d) (name-with "yc_" name))) decls) (error "loop-steps: no walk of " name)) 3)))
			(define b (block-of name))
			(define xs (parameters-of b))
			(define facts (facts-of b))
			(define args (arguments-of b))
			(define values (list (cons 'E args) (cons 'I goal-class) (cons 'F 'E)))
			(define ends (filter (λ (h) (and (eq? (car (cadr h)) 'wi) (eq? (car (caddr (cadr h))) 'wcel))) (vector-ref walk 3)))
			(define (proof-of h)
				(define x (cadr h))
				(define of (and (eq? (car x) 'wi) (caddr x)))
				(cond
					((memq (car h) '(has links m)) (car h))
					((memq h ends) (car h))
					((eq? (car of) 'yi_env) (list 'yg_env (list-proof xs)))
					((eq? (car of) 'yz_is)
						(list 'yg_is (member-proof (index-of (list-ref of 4) (names-of b))) (list 'Lsyl (picked facts (λ (t) (and (eq? (car t) 'yb_bits) (eq? (caddr t) (list-ref of 4))))) 'k)))
					(else (or (let ((p (picked facts (λ (t) (equal? t of))))) (and p (list 'Lsyl p 'k))) (error "loop-steps: what gives " (list name h))))))
			(define binders
				(append
					(list '(Q wff) (append (filter (λ (x) (not (memq x '(I F)))) (vector-ref walk 1)) '(K J class)) (cons 'bound (append (vector-ref walk 2) '(set)))
						'(has "blb_has P") '(keeps "yk_part P L K K yk_all") '(links "Q → yw_links P L") '(m "Q → yi_memory M") '(sets "Q → is_set M ∧ is_set H") (list 'k (text (list 'wi 'Q facts))))
					(map (λ (h) (list (car h) (text (replaced (cadr h) values)))) ends)))
			(define blb (list (name-with "blb_" name)))
			(theorem (name-with "yu_" name) 'local binders (text (list 'wi 'Q (list 'wcel (list 'pair (block-name b) (list 'pair args '(pair M H))) goal-class)))
				(list ':steps
					(list 'body (text (list 'wi 'Q (list 'yi_body 'P 'L goal-class 'E args blb 'M 'H)))
						(ilist '!! (name-with "yc_" name) (append (vector-ref walk 2) (map proof-of (vector-ref walk 3)))))
					(list 'at (text (list 'wcel (list 'pr (block-name b) (list 'pr (types-of b) blb)) 'P)) (list 'ax_mp 'has (name-with "blb_at_" name)))
					(list 'lc_to_block (set-of-block name) (set-of-list args) (types-set xs) 'ym_pair_set 'keeps 'at 'links 'sets 'body))))
		(define (step-theorems decls names) (map (λ (n) (step-theorem decls n)) names))
		(define F
			(add-decls F
				(step-theorems (get backend/baseline/proof/loop-walks:F 'decls '())
					'(next next_record next_record_384 next_record_372 next_record_259 unused next_record_50 next_record_248 next_record_228 next_record_148 next_record_136 next_record_127
						enter enter_141 enter_133 enter_128 enter_123 enter_105 enter_94 enter_87 ended
						sink_const sink_const_39 sink_add sink_add_78 sink_add_83 sink_add_88 sink_add_97 sink_add_106 sink_add_112 sink_exit sink_exit_26))))
		))
