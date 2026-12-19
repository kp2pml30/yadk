# The theorem of `ya-prove sx` with its value in pieces: mm0-c's stack holds terms some 20000 deep, an
# ELF as a list is 80000. (sx-cmd-cut TERM) → (values TOP DEFS): each subterm, the root aside, whose
# height reaches 64 becomes the nullary def sx_cmd_oK, K in postorder; DEFS ((NAME BODY) ...) deepest
# first, TOP the root over them. (sx-cmd-goals ENV CALL OPTIONS WRONG) the declarations for (generate F
# ...): the evaluator's of CALL = V (SX eval eval), the defs of V cut, the local lemmas sx_cmd_eK:
# sx_cmd_oK = W (W the evaluator's value at that place, by the congruences sx_S_eq of the encoding)
# and pub sx_cmd_result: CALL = TOP, or = the evaluator's wrong value of TOP when WRONG
(define-library (sx-cmd chunk)
	(import (owl toplevel) (only (SX eval eval) sx-eval-start sx-eval sx-eval-decls))
	(export sx-cmd-cut sx-cmd-goals sx-cmd-wrong)
	(begin
		(define height 64)

		(define (sym . parts)
			(string->symbol (string-concatenate (map (λ (p) (cond ((string? p) p) ((symbol? p) (symbol->string p)) (else (number->string p 10)))) parts))))

		(define (sx-cmd-wrong t) (if (pair? (cdr t)) (cadr t) (list 'ws_pr t t)))

		# a term → (values TERM' HEIGHT DEFS K), DEFS newest first
		(define (cut e defs k root)
			(if (null? (cdr e))
				(values e 1 defs k)
				(lets ((args h defs k
							(let loop ((xs (cdr e)) (out '()) (h 0) (defs defs) (k k))
								(if (null? xs)
									(values (reverse out) h defs k)
									(lets ((x hx defs k (cut (car xs) defs k #f)))
										(loop (cdr xs) (cons x out) (max h hx) defs k)))))
						(e (cons (car e) args)) (h (+ h 1)))
					(if (and (>= h height) (not root))
						(let ((name (sym "sx_cmd_o" k))) (values (list name) 1 (cons (list name e) defs) (+ k 1)))
						(values e h defs k)))))

		(define (sx-cmd-cut e)
			(lets ((top h defs k (cut e '() 0 #t))) (values top (reverse defs))))

		(define (ax-mps name ps) (fold (λ (acc p) (list 'ax_mp p acc)) name ps))

		(define (sx-cmd-goals env call options wrong)
			(lets ((st (sx-eval-start env 'sxcmd options))
					(v p st (sx-eval st call))
					(decls (sx-eval-decls st))
					(vals (fold (λ (ff d) (let ((x (cadr d))) (if (eq? (car x) 'def) (put ff (cadr x) (list-ref x 5)) ff))) empty decls))
					(see (λ (w) (or (get vals (car w) #f) w)))
					# the value written out
					(tree (let tree ((w v)) (let ((n (see w))) (cons (car n) (map tree (cdr n))))))
					(top defs (sx-cmd-cut tree))
					(cuts (list->ff (map (λ (d) (cons (car d) (cadr d))) defs))))
				# a proof of c = w, c a cut term over defs, w the evaluator's value it writes out; #false by unfolding
				(define (same c w lemma)
					(cond
						((and (null? (cdr c)) (get cuts (car c) #f)) (lemma (car c)))
						((null? (cdr c)) #f)
						(else
							(let* ((n (see w)) (ps (map (λ (xy) (same (car xy) (cdr xy) lemma)) (zip cons (cdr c) (cdr n)))))
								(and (any (λ (x) x) ps) (ax-mps (sym (car c) "_eq") (map (λ (x) (or x 'mEqId)) ps)))))))
				(lets ((places
							# each cut def → the evaluator's value at its place
							(let walk ((c top) (w v) (acc empty))
								(cond
									((and (null? (cdr c)) (get cuts (car c) #f)) => (λ (b) (walk b w (put acc (car c) w))))
									((null? (cdr c)) acc)
									(else (let ((n (see w))) (fold (λ (acc xy) (walk (car xy) (cdr xy) acc)) acc (zip cons (cdr c) (cdr n))))))))
						(lemma (λ (name) (sym "sx_cmd_e" (string->symbol (substring (symbol->string name) 8 (string-length (symbol->string name)))))))
						(rhs (if wrong (sx-cmd-wrong top) top))
						(q (same top v lemma)))
					(append decls
						(map (λ (d) (list 'pub (list 'def (car d) '() '(class ()) '() (cadr d)) #f)) defs)
						(map
							(λ (d)
								(let ((w (get places (car d) #f)))
									(list 'local (list 'theorem (lemma (car d)) '() '() (list 'wceq (list (car d)) w)) (or (same (cadr d) w lemma) 'mEqId))))
							defs)
						(list
							(list 'pub (list 'theorem 'sx_cmd_result '() '() (list 'wceq call rhs))
								(cond ((and p q) (list 'mEqTr p (list 'sxe_sym q))) (p p) (q (list 'sxe_sym q)) (else 'mEqId))))))))))
