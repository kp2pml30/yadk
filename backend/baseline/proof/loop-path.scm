# Paths of several blocks, from the theorems yu_BLOCK on 1 block each
#
#   (path-theorem NAME START THROUGH)   lw_NAME: the state at the block START is in `lc_to` if those are at the ends of the paths that go on only over the blocks THROUGH.
#                                       For `next` it is what its body does, as the states there are at the end already. An end is a premise `to_BLOCK_N` with all that the path says behind Q, but for a refusal, which `lw_refused` has
# lw_digits, lw_unused and lw_types are the same for the loops on the way: what holds where they are left needs nothing of the rounds
(define-library (backend baseline proof loop-path)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof safe) theorem-of replaced)
		(only (backend baseline proof formulas) add-decls run-names)
		(rename (only (backend baseline proof states) name-with theorem all-of parameters-of arguments-of block-name parts-of) (theorem named))
		(only (backend baseline proof closed) block-of)
		(prefix (only (backend baseline proof loop-steps) F) backend/baseline/proof/loop-steps:))
	(export F path-theorem used-of)
	(begin
		(define F (unit "backend/baseline/proof/loop-path"))
		(import-unit F backend/baseline/proof/loop-steps:F)
		(define str string-append)
		(define text term->text)
		(define decls (get backend/baseline/proof/loop-steps:F 'decls '()))
		(define (theorem-by name) (theorem-of (list-ref (or (find (λ (d) (eq? (cadr d) name)) decls) (error "loop-path: no theorem " name)) 3)))

		(def F pub lc_refuses ((E class) (dummy m h set)) wff #"∀ m ∀ h pair u1 (pair m h) ∈ E")
		(theorem F lw_exit_1 ((E class) (bound m h set)) #"lc_refuses E → pair u1 (pair m h) ∈ E"
			(proof (i #"lc_refuses E → ∀ m ∀ h pair u1 (pair m h) ∈ E" Lid) (Lsyl (Lsyl (!! eal h) (!! eal m)) i)))
		(theorem F lw_exit ((E M H class) (m #"is_set M") (h #"is_set H")) #"lc_refuses E → pair u1 (pair M H) ∈ E"
			(proof
				(a #"lc_refuses E → pair u1 (pair m1 h1) ∈ E" (!! lw_exit_1 m1 h1))
				(c #"m1 = M ∧ h1 = H → (pair u1 (pair m1 h1) ∈ E ↔ pair u1 (pair M H) ∈ E)" (by congr))
				(k #"m1 = M → h1 = H → lc_refuses E → pair u1 (pair M H) ∈ E" (by taut a c))
				(k2 #"h1 = H → lc_refuses E → pair u1 (pair M H) ∈ E" (ax_mp m (!! yi_val0 m1 k)))
				(ax_mp h (!! yi_val0 h1 k2))))

		# a term with classes and bound variables for others
		(define (renamed t vars bounds)
			(let loop ((t t))
				(cond
					((symbol? t) (let ((v (assq t vars))) (if v (cdr v) t)))
					((not (pair? t)) t)
					((eq? (car t) 'cv) (let ((v (assq (cadr t) bounds))) (if v (list 'cv (cdr v)) t)))
					(else (cons (car t) (map loop (cdr t)))))))
		(define (end? h) (let ((s (symbol->string (car h)))) (and (> (string-length s) 3) (equal? (substring s 0 3) "to_"))))
		(define (block-called t) # bln_BLOCK
			(let ((s (if (pair? t) (symbol->string (car t)) ""))) (and (> (string-length s) 4) (equal? (substring s 0 4) "bln_") (string->symbol (substring s 4 (string-length s))))))
		(define (values-of args) (let loop ((l (cadr args))) (if (eq? (car l) 'sxd_cons) (cons (caddr (cadr l)) (loop (caddr l))) '())))
		(define (names-of b) (map cadr (parameters-of b)))
		# the proof `T → X` for a part X of the conjunction T, whose leftmost part is the variable Q
		(define (found t x)
			(cond
				((equal? t x) 'Lid)
				((or (not (pair? t)) (not (eq? (car t) 'wa))) #false)
				((found (cadr t) x) => (λ (a) (list 'Lsyl a 'anl)))
				((found (caddr t) x) => (λ (b) (list 'Lsyl b 'anr)))
				(else #false)))
		(define (part t x) (or (found t x) (error "loop-path: no part " (list x 'in t))))
		(define (Lsyl-of up) (λ (p) (list 'Lsyl p up)))

		# The ends of the theorem WHICH_NAME at the values VALUES and the memory MEM behind ANTE. LINKS, SETS and K are the steps that have what the theorem wants there.
		# N is the number of the next step. Gives (N STEPS HYPOTHESES BOUND PROOFS OWN), where OWN are the variables of the theorem itself, and STEPS are in the reversed order
		(define (ends-of name ante vals mem j through leaf n links sets k)
			(define th (theorem-by (name-with "yu_" name)))
			(define vars (ilist (cons 'Q ante) (cons 'M mem) (cons 'J j) (zip cons (names-of (block-of name)) vals)))
			(define own (map (λ (s) (cons s (name-with (symbol->string s) n))) (vector-ref th 2)))
			(let loop ((ends (filter end? (vector-ref th 3))) (n (+ n 1)) (steps '()) (hyps '()) (bound (map cdr own)) (proofs '()))
				(if (null? ends)
					(list n steps hyps bound (reverse proofs) (map cdr own))
					(let* ((x (renamed (cadr (car ends)) vars own)) (from (cadr x)) (state (cadr (caddr x))) (rest (caddr state)) (to (block-called (cadr state))) (up (part from ante))
							(called (λ (what) (name-with (symbol->string what) n))))
						(if (not to)
							(loop (cdr ends) (+ n 1) steps hyps bound (cons (leaf #false from state (Lsyl-of up) #false #false #false) proofs))
							(let* ((b (block-of to)) (args (values-of (cadr rest))) (mem2 (cadr (caddr rest))) (still (equal? mem2 mem))
									(facts (replaced (all-of (parts-of b)) (cons (cons 'M mem2) (zip cons (names-of b) args))))
									(given
										(list
											(list (called 'k) (text (list 'wi from facts)) (list 'iand (if still (list 'Lsyl (list 'Lsyl 'anl k) up) (part from (list 'yi_memory mem2))) 'anr))
											(list (called 't) (text (list 'wi from (list 'wa (list 'is_set mem2) '(is_set H)))) (if still (list 'Lsyl sets up) (list 'iand '(La1i set_is_set) (list 'Lsyl (list 'Lsyl 'anr sets) up))))
											(list (called 'l) (text (list 'wi from '(yw_links P L))) (list 'Lsyl links up))))
									(steps (append given steps)))
								(if (memq to through)
									(let ((r (ends-of to from args mem2 j through leaf (+ n 1) (called 'l) (called 't) (called 'k))))
										(loop (cdr ends) (car r)
											(cons (list (called 's) (text x) (ilist '!! (name-with "yu_" to) (append (list-ref r 5) (ilist 'has 'keeps (called 'l) (called 't) (called 'k) (list-ref r 4))))) (append (cadr r) steps))
											(append (caddr r) hyps) (append (list-ref r 3) bound) (cons (called 's) proofs)))
									(let ((p (leaf to from state (Lsyl-of up) (called 'l) (called 't) (called 'k))) (name (name-with (str "to_" (symbol->string to) "_") n)))
										(if p
											(loop (cdr ends) (+ n 1) steps hyps bound (cons p proofs))
											(loop (cdr ends) (+ n 1) steps (cons (list name (text x)) hyps) bound (cons name proofs)))))))))))
		(define (refused-leaf to from state lifted links sets k) (and (eq? to 'refused) (list 'lw_refused 'has 'keeps links 'refuses sets k)))

		(define (given-at facts) (list '(has "blb_has P") '(keeps "yk_part P L K K yk_all") '(links "Q → yw_links P L") '(refuses "lc_refuses E") '(sets "Q → is_set M ∧ is_set H") (list 'k (text (list 'wi 'Q facts)))))
		(define (state-of b) (list 'pair (block-name b) (list 'pair (arguments-of b) '(pair M H))))
		(define (classes-at b) (let loop ((xs (append '(P L K E J M H) (append (names-of b) run-names))) (r '())) (if (null? xs) (reverse (cons 'class r)) (loop (cdr xs) (if (memq (car xs) r) r (cons (car xs) r))))))
		(define (path-theorem name start through)
			(define body? (eq? start 'next))
			(define b (block-of start))
			(define r (ends-of start 'Q (names-of b) 'M 'J through refused-leaf 1 'links 'sets 'k))
			(named (name-with "lw_" name) 'local
				(append (list '(Q wff) (classes-at b) (cons 'bound (append (reverse (list-ref r 3)) '(set)))) (append (given-at (all-of (parts-of b))) (reverse (caddr r))))
				(text (list 'wi 'Q (if body? (list 'yi_body 'P 'L '(lc_to P L K E J) 'E (arguments-of b) (list (name-with "blb_" start)) 'M 'H) (list 'wcel (state-of b) '(lc_to P L K E J)))))
				(cons ':steps
					(append (reverse (cadr r))
						(list (ilist '!! (name-with (if body? "yd_" "yu_") start) (append (list-ref r 5) (append (if body? '(has links k) '(has keeps links sets k)) (list-ref r 4)))))))))

		# --Loops. NAME is the head with the parameters VARYING, W the class of its states by loop-steps.scm
		(define set-names '((X1 . v1) (X2 . v2) (X3 . v3) (M . vm)))
		(define (loop-theorem name varying w through leaf premises)
			(define b (block-of name))
			(define facts (all-of (parts-of b)))
			(define of-set (map (λ (x) (cons x (list 'cv (cdr (assq x set-names))))) varying))
			(define vs (map cadr (map cdr of-set)))
			(define j (list 'union_class w '(lc_to P L K E J)))
			(define inside (list 'wa 'Q (replaced facts of-set)))
			(define mem (replaced 'M of-set))
			(define r (ends-of name inside (map (λ (x) (replaced x of-set)) (names-of b)) mem j through (leaf (name-with (str "yl_" (symbol->string name)) "_again") (append (map (λ (v) (name-with "z" v)) vs) '(zx))) 1 'li 'si 'ki))
			(named (name-with "lw_" name) 'local
				(append (list '(Q wff) (classes-at b)) (append (given-at facts) premises))
				(text (list 'wi 'Q (list 'wcel (state-of b) '(lc_to P L K E J))))
				(cons ':steps
					(append
						(list
							(list 'li (text (list 'wi inside '(yw_links P L))) '(Lsyl links anl))
							(list 'si (text (list 'wi inside (list 'wa (list 'is_set mem) '(is_set H)))) (if (memq 'M varying) '(iand (La1i set_is_set) (Lsyl (Lsyl anr sets) anl)) '(Lsyl sets anl)))
							(list 'ki (text (list 'wi inside (replaced facts of-set))) 'anr))
						(append (reverse (cadr r))
							(list
								(ilist '!! (name-with "yl_" name) (append vs (list 'x 'has 'keeps 'links 'si '(Lsyl anl sets) 'k (ilist '!! (name-with "yd_" name) (append (list-ref r 5) (ilist 'has 'li 'ki (list-ref r 4)))))))))))))
		(define (run-term head . xs) (cons head (append xs (cdr run-names)))) # without the arena

		# the text of a refusal and its exit
		(define F
			(add-decls F
				(list
					(loop-theorem 'digits '(X1 X2 X3 M) (run-term 'lc_at_digits 'L 'H 'A) '(refused_18)
						(λ (again vs)
							(λ (to from state lifted links sets k)
								(if to
									(ilist '!! again (append vs (list (list 'Lsyl 'anl sets) k)))
									(list 'La1i (list 'ax_mp 'refuses '(lw_exit set_is_set yr_pr_set))))))
						'()))))
		(define F
			(add-decls F
				(let ((b (block-of 'refused)))
					(define r (ends-of 'refused 'Q (names-of b) 'M 'J '() (λ (to from state lifted links sets k) (list 'lw_digits 'has 'keeps links 'refuses sets k)) 1 'links 'sets 'k))
					(list
						(named 'lw_refused 'local (append (list '(Q wff) (classes-at b)) (given-at (all-of (parts-of b)))) (text (list 'wi 'Q (list 'wcel (state-of b) '(lc_to P L K E J))))
							(cons ':steps (append (reverse (cadr r)) (list (ilist '!! 'yu_refused (append (list-ref r 5) (ilist 'has 'keeps 'links 'sets 'k (list-ref r 4))))))))))))

		# the loops over the words of a record that its op doesn't use, and over the types of the parameters of a block
		(define (leaving block)
			(λ (again vs)
				(λ (to from state lifted links sets k)
					(cond
						((eq? to 'refused) (refused-leaf to from state lifted links sets k))
						((eq? to block) (list 'yl_done 'ym_pair_set (list 'Lsyl 'to (list 'iand (list 'Lsyl 'anl (lifted 'Lid)) 'anr))))
						(else (ilist '!! again (append vs (list (list 'Lsyl 'anl sets) k))))))))
		(define (to-premise name vals) # the state that a loop leaves for, the same at each round
			(define b (block-of name))
			(define by (zip cons (names-of b) vals))
			(list 'to (text (replaced (list 'wi (list 'wa 'Q (all-of (cdr (parts-of b)))) (list 'wcel (state-of b) '(lc_to P L K E J))) by))))
		(define used-of '(yw_lshr (u40) (Tb1 (Tb1 (u1))) (yw_get M (pAdd (pAdd A (blf_used)) (pMul X6 (u8))))))
		(define F
			(add-decls F
				(list
					(loop-theorem 'types '(X1) (run-term 'lc_at_types 'L 'A 'X3 'X4 'X5 'X6 'M 'H) '() (leaving 'next_record_136) (list (to-premise 'next_record_136 '(A X3 X4 X5 X6))))
					(loop-theorem 'unused '(X1 X2) (run-term 'lc_at_unused 'L 'A 'X4 'X5 'X6 'M 'H) '(next_record_50) (leaving 'next_record_248) (list (to-premise 'next_record_248 (list 'A 'X4 'X5 'X6 used-of)))))))
		# the 4 parts of the way
		(define F
			(add-decls F
				(list
					(path-theorem "start" 'next '(next_record next_record_384 next_record_372 next_record_259))
					(path-theorem "checks" 'next_record_248 '(next_record_228 next_record_148))
					(path-theorem "copy" 'next_record_136 '(next_record_127))
					(path-theorem "enter" 'enter '(enter_141))
					(path-theorem "held" 'enter_123 '(enter_105 enter_94 enter_87)))))
		))
