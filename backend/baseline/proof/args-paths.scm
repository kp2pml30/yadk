# Rounds of the loops of `arguments`, and paths of several blocks, from the theorems ag_u_BLOCK on 1 block each
#
#   (path-theorem NAME START THROUGH)   ag_p_NAME: the state at the block START is in `ob_to` if those are at the ends of the paths that go on only over the blocks THROUGH.
#                                       An end is a premise `to_BLOCK_N` with all that the path says behind Q
#   (round-theorems NAME VARYING INV MORE THROUGH)
#                                       the theorems of `kept-theorems`, and ag_r_NAME: the state at the head NAME is in `ob_to` if INV holds there, and if a round over THROUGH that
#                                       starts with INV has it again, `on_N` for each way back, and the other ends, `to_BLOCK_N`, are in `ob_to`
(define-library (backend baseline proof args-paths)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof safe) theorem-of replaced)
		(only (backend baseline proof formulas) run-names ghost-words)
		(rename (only (backend baseline proof states) name-with theorem all-of parameters-of arguments-of block-name parts-of) (theorem named))
		(only (backend baseline proof closed) block-of)
		(only (backend baseline proof args-to) kept-theorems)
		(prefix (only (backend baseline proof args-walks) F) backend/baseline/proof/args-walks:))
	(export F path-theorem round-theorems)
	(begin
		(define F (unit "backend/baseline/proof/args-paths"))
		(import-unit F backend/baseline/proof/args-walks:F)
		(define str string-append)
		(define text term->text)
		(define decls (get backend/baseline/proof/args-walks:F 'decls '()))
		(define (theorem-by name) (theorem-of (list-ref (or (find (λ (d) (eq? (cadr d) name)) decls) (error "args-paths: no theorem " name)) 3)))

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
		(define (with-alone name rest) (if (assq 'alone (vector-ref (theorem-by (name-with "ag_u_" name)) 3)) (cons 'al rest) rest))
		# the proof `T → X` for a part X of the conjunction T, whose leftmost part is the variable Q
		(define (found t x)
			(cond
				((equal? t x) 'Lid)
				((or (not (pair? t)) (not (eq? (car t) 'wa))) #false)
				((found (cadr t) x) => (λ (a) (list 'Lsyl a 'anl)))
				((found (caddr t) x) => (λ (b) (list 'Lsyl b 'anr)))
				(else #false)))
		(define (part t x) (or (found t x) (error "args-paths: no part " (list x 'in t))))

		# The ends of the theorem ag_u_NAME at the values VALUES and the memory MEM behind ANTE. LINKS, SETS and K are the steps that have what the theorem wants there.
		# N is the number of the next step. Gives (N STEPS HYPOTHESES BOUND PROOFS OWN), where OWN are the variables of the theorem itself, and STEPS are in the reversed order
		(define (ends-of name ante vals mem j through leaf n links alone sets k)
			(define th (theorem-by (name-with "ag_u_" name)))
			(define vars (ilist (cons 'Q ante) (cons 'M mem) (cons 'J j) (zip cons (names-of (block-of name)) vals)))
			(define own (map (λ (s) (cons s (name-with (symbol->string s) n))) (vector-ref th 2)))
			(let loop ((ends (filter end? (vector-ref th 3))) (n (+ n 1)) (steps '()) (hyps '()) (bound (map cdr own)) (proofs '()))
				(if (null? ends)
					(list n steps hyps bound (reverse proofs) (map cdr own))
					(let* ((x (renamed (cadr (car ends)) vars own)) (from (cadr x)) (state (cadr (caddr x))) (rest (caddr state)) (to (block-called (cadr state))) (up (part from ante))
							(called (λ (what) (name-with (symbol->string what) n))))
						(if (not to)
							(let ((p (leaf #false n from state #false #false #false)))
								(loop (cdr ends) (+ n 1) steps (append (cdr p) hyps) bound (cons (car p) proofs)))
							(let* ((b (block-of to)) (args (values-of (cadr rest))) (mem2 (cadr (caddr rest))) (still (equal? mem2 mem))
									(facts (replaced (all-of (parts-of b)) (cons (cons 'M mem2) (zip cons (names-of b) args))))
									(given
										(list
											(list (called 'k) (text (list 'wi from facts)) (list 'iand (if still (list 'Lsyl (list 'Lsyl 'anl k) up) (part from (list 'yi_memory mem2))) 'anr))
											(list (called 't) (text (list 'wi from (list 'wa (list 'is_set mem2) '(is_set H)))) (if still (list 'Lsyl sets up) (list 'iand '(La1i set_is_set) (list 'Lsyl (list 'Lsyl 'anr sets) up))))
											(list (called 'al) (text (list 'wi from '(yw_alone L))) (list 'Lsyl alone up))
											(list (called 'l) (text (list 'wi from '(yw_links P L))) (list 'Lsyl links up))))
									(steps (append given steps)))
								(if (memq to through)
									(let ((r (ends-of to from args mem2 j through leaf (+ n 1) (called 'l) (called 'al) (called 't) (called 'k))))
										(define al (if (assq 'alone (vector-ref (theorem-by (name-with "ag_u_" to)) 3)) (list (called 'al)) '()))
										(loop (cdr ends) (car r)
											(cons (list (called 's) (text x) (ilist '!! (name-with "ag_u_" to) (append (list-ref r 5) (ilist 'has 'keeps 'inn (called 'l) (called 't) (append al (cons (called 'k) (list-ref r 4))))))) (append (cadr r) steps))
											(append (caddr r) hyps) (append (list-ref r 3) bound) (cons (called 's) proofs)))
									(let ((p (leaf to n from state args mem2 (list (called 't) (called 'k)))))
										(loop (cdr ends) (+ n 1) steps (append (cdr p) hyps) bound (cons (car p) proofs))))))))))
		(define (end-name to n) (name-with (str "to_" (if to (symbol->string to) "back") "_") n))

		(define given '((has "blb_has P") (keeps "yk_part P L (inter_class K G) K yk_all") (inn "ag_in ⊆ G") (links "Q → yw_links P L") (alone "Q → yw_alone L") (sets "Q → is_set M ∧ is_set H")))
		(define (given-at facts) (append given (list (list 'k (text (list 'wi 'Q facts))))))
		(define (state-of b) (list 'pair (block-name b) (list 'pair (arguments-of b) '(pair M H))))
		(define (each xs) (let loop ((xs xs) (r '())) (if (null? xs) (reverse (cons 'class r)) (loop (cdr xs) (if (memq (car xs) r) r (cons (car xs) r))))))
		(define run-classes '(P L K G E J M H))
		(define (path-theorem name start through)
			(define b (block-of start))
			(define (leaf to n from state args mem given) (let ((h (end-name to n))) (list h (list h (text (list 'wi from (list 'wcel state '(ob_to P L K G E J))))))))
			(define r (ends-of start 'Q (names-of b) 'M 'J through leaf 1 'links 'alone 'sets 'k))
			(define al (if (assq 'alone (vector-ref (theorem-by (name-with "ag_u_" start)) 3)) '(alone) '()))
			(named (name-with "ag_p_" name) 'local
				(append (list '(Q wff) (each (append run-classes (append (names-of b) (append run-names (ghost-words start))))) (cons 'bound (append (reverse (list-ref r 3)) '(set)))) (append (given-at (all-of (parts-of b))) (reverse (caddr r))))
				(text (list 'wi 'Q (list 'wcel (state-of b) '(ob_to P L K G E J))))
				(cons ':steps
					(append (reverse (cadr r))
						(list (ilist '!! (name-with "ag_u_" start) (append (list-ref r 5) (ilist 'has 'keeps 'inn 'links 'sets (append al (cons 'k (list-ref r 4)))))))))))

		# --Loops
		(define set-names '((X1 . v1) (X2 . v2) (X3 . v3) (X4 . v4) (M . vm)))
		(define (round-theorem name varying inv more through)
			(define b (block-of name))
			(define facts (all-of (parts-of b)))
			(define of-set (map (λ (x) (cons x (list 'cv (cdr (assq x set-names))))) varying))
			(define vs (map cadr (map cdr of-set)))
			(define all (append (names-of b) (cons 'M (cons 'H (append run-names (append (ghost-words name) more))))))
			(define fixed (let loop ((xs all) (r '())) (if (null? xs) (reverse r) (loop (cdr xs) (if (or (memq (car xs) varying) (memq (car xs) r)) r (cons (car xs) r))))))
			(define w (ilist (name-with "ag_w_" name) 'L fixed))
			(define j (list 'union_class w '(ob_to P L K G E J)))
			(define known (list 'wa facts inv))
			(define inside (list 'wa 'Q (replaced known of-set)))
			(define mem (replaced 'M of-set))
			(define (leaf to n from state args mem2 given)
				(if (eq? to name)
					(let ((h (name-with "on_" n)))
						(list (ilist '!! (name-with "ag_a_" name) (append (map (λ (v) (name-with "z" v)) vs) (list 'zx (list 'Lsyl 'anl (car given)) (list 'iand (cadr given) h))))
							(list h (text (list 'wi from (replaced inv (cons (cons 'M mem2) (zip cons (names-of b) args))))))))
					(let ((h (end-name to n)))
						(list (list 'ag_done 'ym_pair_set h) (list h (text (list 'wi from (list 'wcel state '(ob_to P L K G E J)))))))))
			(define r (ends-of name inside (map (λ (x) (replaced x of-set)) (names-of b)) mem j through leaf 1 'li 'ai 'si 'ki))
			(define al (if (assq 'alone (vector-ref (theorem-by (name-with "ag_d_" name)) 3)) '(ai) '()))
			(named (name-with "ag_r_" name) 'local
				(append (list '(Q wff) (each (append run-classes (append (names-of b) (append run-names (append (ghost-words name) more))))) (cons 'bound (append vs (append (reverse (list-ref r 3)) '(set)))))
					(append (given-at facts) (cons (list 'start (text (list 'wi 'Q inv))) (reverse (caddr r)))))
				(text (list 'wi 'Q (list 'wcel (state-of b) '(ob_to P L K G E J))))
				(cons ':steps
					(append
						(list
							(list 'li (text (list 'wi inside '(yw_links P L))) '(Lsyl links anl))
							(list 'ai (text (list 'wi inside '(yw_alone L))) '(Lsyl alone anl))
							(list 'si (text (list 'wi inside (list 'wa (list 'is_set mem) '(is_set H)))) (if (memq 'M varying) '(iand (La1i set_is_set) (Lsyl (Lsyl anr sets) anl)) '(Lsyl sets anl)))
							(list 'ki (text (list 'wi inside (replaced facts of-set))) '(Lsyl anl anr)))
						(append (reverse (cadr r))
							(list
								(ilist '!! (name-with "ag_l_" name) (append vs (list 'x 'has 'keeps 'inn 'links 'si '(Lsyl anl sets) '(iand k start)
									(ilist '!! (name-with "ag_d_" name) (append (list-ref r 5) (ilist 'has 'li (append al (cons 'ki (list-ref r 4)))))))))))))))
		(define (round-theorems name varying inv more through) (append (kept-theorems name varying inv more) (list (round-theorem name varying inv more through))))
		))
