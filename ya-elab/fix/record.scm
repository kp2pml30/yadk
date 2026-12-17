# (core mm1)'s fresh, which also says on stderr what the dummies it makes are for: ya-elab/fix-fresh.scm
# puts (fresh-at FILE OFFSET) for fresh in a copy of a source, the call at byte OFFSET of FILE. A call
# writes 1 line, (fresh FILE OFFSET DECL DUMMY ...), DUMMY (NAME SORT ORIGIN USE ...) in the order made:
#   ORIGIN  arg when an argument left out or a hole became the dummy, unfold when it only names a dummy
#           of a definition that unification unfolded
#   USE     (THEOREM INDEX BINDERS PATH OWN SAID TERM) for an application an argument of which, that of
#           binder INDEX, names the dummy; BINDERS its binders, b for a bound one and r; PATH where it is
#           in the term fresh refines; OWN whether it is there and not in what closed another goal;
#           SAID whether a hypothesis or the conclusion of THEOREM mentions the binder; TERM the
#           argument, with _ for what is not on the way to the dummy. An arg dummy has the
#           applications it is an argument of, in order, an unfold one those with the fewest binders

(define-library (fix record)
	(import (owl toplevel) (ya store) (mm0 env) (core context) (core tactic) (only (core error) sexp-text))
	(export fresh-at)
	(begin
		(define max-uses 12)

		(define (mentions? e x) (if (pair? e) (any (λ (y) (mentions? y x)) e) (eq? e x)))

		(define (kinds t)
			(string->symbol (list->string (map (λ (b) (if (eq? (binder-kind b) 'bound) #\b #\r)) (thm-args t)))))

		# xs and x, which has cost c, the cheapest first and the oldest of a cost, at most max-uses
		(define (add-use xs c x)
			(let ((out (let loop ((xs xs)) (if (or (null? xs) (< c (caar xs))) (cons (cons c x) xs) (cons (car xs) (loop (cdr xs)))))))
				(if (> (length out) max-uses) (take out max-uses) out)))

		# metavariable of ms → its uses in the proof of goal id, NAMES giving each its name
		(define (uses s id names)
			(define S (state-get s 'S))
			(define ctx (state-get s 'ctx))
			(define (view t) ((store-view S) (state-get s 'st) t))
			(define (deref t) ((store-deref S) (state-get s 'st) t))

			# the metavariables of names in term t: (values METAS MEMO)
			(define (inside t memo)
				(lets ((t (deref t)) (old (get memo t #f)))
					(if old
						(values old memo)
						(lets ((kind x args (view t)))
							(cond
								((eq? kind 'meta) (values (if (get names t #f) (list t) '()) memo))
								((eq? kind 'app)
									(let loop ((as args) (out '()) (memo memo))
										(if (null? as)
											(values out (put memo t out))
											(lets ((ms memo (inside (car as) memo)))
												(loop (cdr as) (fold (λ (out m) (if (memq m out) out (cons m out))) out ms) memo)))))
								(else (values '() memo)))))))

			(define (way t m memo)
				(let walk ((t t))
					(lets ((t (deref t)) (kind x args (view t)))
						(if (eq? kind 'app)
							(cons (ctx-name ctx x)
								(let loop ((as args) (found #f))
									(if (null? as)
										'()
										(lets ((ms memo (inside (car as) memo)) (here (and (not found) (memq m ms))))
											(cons (if here (walk (car as)) '_) (loop (cdr as) (or found here)))))))
							(get names m #f)))))

			(define (app n own acc memo)
				(lets ((name (cadr n)) (t (ctx-thm ctx name)) (says (cons (thm-concl t) (map cadr (thm-hyps t)))) (ks (kinds t)) (cost (length (thm-args t))))
					(let loop ((bs (thm-args t)) (as (caddr n)) (i 0) (acc acc) (memo memo))
						(if (null? bs)
							(values acc memo)
							(lets ((ms memo (inside (car as) memo)) (alone (deref (car as))))
								(loop (cdr bs) (cdr as) (+ i 1)
									(fold
										(λ (acc m)
											# an argument alone goes before any term it is in
											(put acc m
												(add-use (get acc m '()) (if (eq? m alone) -1 cost)
													(λ (memo) (list name i ks (list-ref n 4) own (mentions? says (binder-name (car bs))) (way (car as) m memo))))))
										acc ms)
									memo))))))

			(define (node n own within acc memo)
				(define (all-of ps acc memo)
					(if (null? ps) (values acc memo) (lets ((acc memo (node (car ps) own within acc memo))) (all-of (cdr ps) acc memo))))
				(case (car n)
					((goal)
						(let ((p (get (state-get s 'assigned) (cadr n) #f)))
							(if p (node p (and own (eq? (cadr n) id)) within acc memo) (values acc memo))))
					((hyp)
						(let ((h (get (state-get s 'haves) (cadr n) #f)))
							(if (and h (not (memq (cadr n) within))) (node (list 'goal h) #f (cons (cadr n) within) acc memo) (values acc memo))))
					((conv) (node (cadddr n) own within acc memo))
					((app) (lets ((acc memo (app n own acc memo))) (all-of (cadddr n) acc memo)))
					(else (values acc memo))))

			(lets ((found memo (node (list 'goal id) #t '() empty empty)))
				(ff-map (λ (m us) (map (λ (u) ((cdr u) memo)) (filter (λ (u) (or (= (car u) -1) (> (caar us) -1))) us))) found)))

		# the metavariables refine made, as what they are bound to
		(define (made s)
			(ff-fold (λ (ff m sort) (put ff ((store-deref (state-get s 'S)) (state-get s 'st) m) #t)) empty (state-get s 'msorts)))

		# the first n names metas-to-dummies gives
		(define (next-names s n)
			(let loop ((i 1) (n n))
				(let ((x (string->symbol (string-append "aux" (number->string i 10)))))
					(cond
						((= n 0) '())
						((get (state-get s 'vars) x #f) (loop (+ i 1) n))
						(else (cons x (loop (+ i 1) (- n 1))))))))

		(define (dummies s id ms)
			(lets ((names (list->ff (zip cons (map car ms) (next-names s (length ms))))) (args (made s)) (of (uses s id names)))
				(map (λ (m) (ilist (get names (car m) #f) (cdr m) (if (get args (car m) #f) 'arg 'unfold) (get of (car m) '()))) ms)))

		(define (fresh-at file offset)
			(λ (pre)
				(λ (s)
					(let ((goals (state-get s 'goals)) (r ((refine pre) s)))
						(if (not (result-ok? r))
							r
							(lets ((s (result-state r)) (ms (proof-metas s)))
								(debug-print
									(sexp-text
										(append (list 'fresh file offset (state-get s 'decl))
											(if (null? ms) '() (dummies s (goal-id (car goals)) ms)))))
								(metas-to-dummies s)))))))))
