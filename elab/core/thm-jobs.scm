# The generated theorems of a program proven in jobs of (ya par), a batch at a time, for run-decls's
# 'theorem-jobs. A job proves a chunk of consecutive theorems on what they mention, transitively, of the
# declarations before them, so it holds neither the others nor their proofs. It gives back the MMB
# objects of its theorems; the run proves those it has none of itself, in their place, and reports
# what is wrong with them. No key of a cached result covers what is here: units have no such jobs

(define-library (core thm-jobs)
	(import (owl toplevel) (mm0 env) (core error) (core context) (core elab) (only (ya par) par-try))
	(export theorem-jobs)
	(begin
		# theorems of a chunk, and chunks of a batch per thread
		(define chunk-size 32)
		(define chunks-per-thread 8)

		# an item (KIND NAME VIS DECL PROOF) as run-decls takes them
		(define (item-decl x) (cadddr x))
		(define (item-proof x) (car (list-ref x 4)))
		(define (theorem? x) (eq? (car x) 'theorem))

		# a proof a job can take: data with no text, which needs the notations, and no steps, which need
		# the tactics
		(define (job-proof? p)
			(define (plain? p)
				(if (pair? p) (and (plain? (car p)) (plain? (cdr p))) (or (symbol? p) (null? p) (number? p))))
			(and (plain? p) (not (and (pair? p) (eq? (car p) ':steps)))))

		(define (provable? x) (and (theorem? x) (job-proof? (item-proof x))))

		# DECLS as an item that declares them
		(define (declared ds) (list 'cached "job" #f "" (cons '() (map (λ (d) (list 'pub d)) ds))))

		# What theorems xs, (NUMBER . ITEM) ..., of the batch and names more mention, transitively, that is
		# declared before each: (values DECLS ITEMS), DECLS of env, ITEMS ((NUMBER . DECL) ...) of the
		# batch in its order but for xs. near is an ff of name → (NUMBER . ITEM)
		(define (mentioned env near more xs)
			(define own (fold (λ (ff x) (put ff (car x) #t)) empty xs))
			# acc: (SEEN DECLS ITEMS); what x mentions is declared before item number limit
			(define (walk x limit acc)
				(cond
					((pair? x) (walk (cdr x) limit (walk (car x) limit acc)))
					((or (not (symbol? x)) (get (car acc) x #f)) acc)
					(else
						(let ((item (get near x #f)) (seen (put (car acc) x #t)))
							(cond
								((and item (< (car item) limit))
									(lets ((n (car item)) (d (item-decl (cdr item))))
										(if (get own n #f)
											(cons seen (cdr acc))
											(walk d n (list seen (cadr acc) (cons (cons n d) (caddr acc)))))))
								((or (env-term env x) (env-thm env x)) => (λ (d) (walk d 0 (list seen (cons d (cadr acc)) (caddr acc)))))
								(else acc))))))
			(let ((acc
						(fold (λ (acc x) (walk (cons (item-decl (cdr x)) (if (provable? (cdr x)) (item-proof (cdr x)) '())) (car x) acc))
							(walk more 0 (list empty '() '())) xs)))
				(values (cadr acc) (sort (λ (a b) (< (car a) (car b))) (caddr acc)))))

		# the coercions in scope of ctx, each once, which terms need though they do not mention them
		(define (coercions ctx)
			(define (add acc d)
				(cond
					((eq? (car d) 'file) (fold add acc (cddr d)))
					((and (eq? (decl-kind d) 'coercion) (not (get (car acc) (decl-name d) #f)))
						(cons (put (car acc) (decl-name d) #t) (cons d (cdr acc))))
					(else acc)))
			(reverse (cdr (fold add
				(fold (λ (acc unit) (fold add acc (get (or (ctx-get ctx 'own) empty) unit '()))) (cons empty '()) (reverse (ctx-get ctx 'order)))
				(reverse (ctx-get ctx 'steps))))))

		# what proofs may come to cite without naming it: extra-args apply modus ponens, as MM1's
		# refine-extra-args; the run proves what cites more
		(define (hidden options) (if (get options 'extra-args #f) '(ax_mp) '()))

		# the items the job of theorems xs, (NUMBER . ITEM) ..., runs; a theorem it cannot prove is only
		# declared
		(define (job-items env sorts coes near more xs)
			(lets ((decls items (mentioned env near (append coes more) xs))
					(term? (λ (d) (memq (decl-kind d) '(term def))))
					(terms (sort (λ (a b) (< (env-term-rank env (decl-name a)) (env-term-rank env (decl-name b)))) (filter term? decls))))
				(cons (declared (append sorts terms coes (remove term? decls)))
					(let merge ((bs items) (xs xs))
						(cond
							((null? xs) '())
							((and (pair? bs) (< (car (car bs)) (car (car xs)))) (cons (declared (list (cdr (car bs)))) (merge (cdr bs) xs)))
							(else
								(let ((x (cdr (car xs))))
									(cons (if (provable? x) x (declared (list (item-decl x)))) (merge bs (cdr xs))))))))))

		# ((NAME STEPS :object PIECES SHARED) ...) of the theorems of items proven
		(define (prove-items S run items)
			(lets ((outs pubs prof (run-decls run S items)))
				(foldr
					(λ (o out)
						(if (and (not (error? o)) (pair? (cadr o)) (eq? (car (cadr o)) ':object)) (cons (cons (car o) (cons (caddr o) (cadr o))) out) out))
					'() outs)))

		# the items ds starts with that jobs take, up to limit theorems: (values CHUNKS NEAR TAIL), a chunk
		# ((NUMBER . THEOREM) ...), near as mentioned has it, the first of a name
		(define (chunks-of ds limit)
			(define (close chunk out) (if (any (λ (x) (provable? (cdr x))) chunk) (cons (reverse chunk) out) out))
			(let loop ((ds ds) (i 1) (n 0) (near empty) (chunk '()) (out '()))
				(if (or (= n limit) (null? ds) (not (value-item? (car ds))))
					(values (reverse (close chunk out)) near ds)
					(lets ((x (car ds)) (near (if (get near (cadr x) #f) near (put near (cadr x) (cons i x)))))
						(cond
							((not (theorem? x)) (loop (cdr ds) (+ i 1) n near chunk out))
							((= 0 (remainder (+ n 1) chunk-size)) (loop (cdr ds) (+ i 1) (+ n 1) near '() (close (cons (cons i x) chunk) out)))
							(else (loop (cdr ds) (+ i 1) (+ n 1) near (cons (cons i x) chunk) out)))))))

		# run's 'theorem-jobs for threads threads: RUN CTX DS → (TAIL . OUTCOMES), the batch that items ds,
		# which start with one of a value, begin with: TAIL the items after it, OUTCOMES an ff of the name
		# of each theorem of it proven → (STEPS . OUTCOME)
		(define (theorem-jobs S threads)
			(λ (run ctx ds)
				(lets ((chunks near tail (chunks-of ds (* threads chunks-per-thread chunk-size))))
					(if (null? chunks)
						(cons tail empty)
						(lets ((env (ctx-get ctx 'env))
								(sorts (map (λ (s) (list 'sort s (env-sort env s))) (car (env-names env))))
								(coes (coercions ctx))
								(more (hidden (ctx-get ctx 'options)))
								(options (ff-fold (λ (out k v) (cons (list 'option #f k "" v) out)) '() (ctx-get ctx 'options)))
								(jrun (fold (λ (ff k) (put ff k (opt run k))) (put empty 'objects #t) '(store fuel format)))
								(results
									(par-try (λ (items) (prove-items S jrun (append options items)))
										(map (λ (xs) (job-items env sorts coes near more xs)) chunks))))
							(cons tail
								(fold (λ (ff r) (if r (fold (λ (ff o) (put ff (car o) (cdr o))) ff (car r)) ff)) empty results)))))))))
