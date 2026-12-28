# In a refine term, ,collect proves G -> T from G's conjunction tree.
# Prefer an entire subtree (shallowest first), otherwise build T's conjunctions.
(define-library (logic zf collect)
	(import (owl toplevel)
		(only (mm0 env) binder-kind)
		(logic zf disjunction)
		(only (core context) ctx-thm ctx-def ctx-get)
		(only (core conv) unfold-app)
		(only (core error) elide math-text)
		(only (core tactic) state-get term-sexp has-meta? fail-at elab-proof))
	(export collect collect-or)
	(begin
		# Count occurrences, not shared nodes: substitution may duplicate arguments.
		(define (weight e)
			(define (walk e n)
				(cond ((or (> n 4096) (null? e)) n)
					((pair? e) (walk (cdr e) (walk (car e) n)))
					(else (+ n 1))))
			(walk e 0))

		# Only open transparent heads on the way to wa. Never enter an
		# implication or binder, nor introduce a definition's dummy variables.
		(define (conjunction c e)
			(let loop ((e e) (n 8))
				(and (pair? e)
					(cond ((eq? (car e) 'wa) e)
						((eq? (car e) 'wi) #f)
						(else
							(let ((d (ctx-def c (car e))))
								(and d (null? (caddr d))
									(not (any (λ (b) (eq? (binder-kind b) 'bound)) (car d)))
									(cadr d) (not (eq? (cadr d) #true))
									(if (or (= n 0) (> (* (weight e) (weight (cadr d))) 4096)) 'limit
										(let ((v (unfold-app c e))) (and v (loop v (- n 1))))))))))))

		# Index G breadth first so a large branch cannot consume its sibling's
		# budget. Paths run from the fact back to G, with the last step first.
		(define (facts c g)
			(let loop ((todo (list (list g))) (next '()) (out '()) (fuel 256) (cut #f))
				(cond ((and (null? todo) (null? next)) (values (reverse out) cut))
					((= fuel 0) (values (reverse out) #true))
					((null? todo) (loop (reverse next) '() out fuel cut))
					(else
						(lets ((entry (car todo)) (path (cdr entry)) (a (conjunction c (car entry))))
							(loop (cdr todo)
								(if (pair? a) (cons (cons (caddr a) (cons 'anr path))
									(cons (cons (cadr a) (cons 'anl path)) next)) next)
								(cons entry out) (- fuel 1) (or cut (eq? a 'limit))))))))

		(define (project path)
			(if (null? path) 'Lid
				(fold (λ (p step) (list (if (eq? step 'anl) 'anwl 'anwr) p)) (car path) (cdr path))))

		# Only open a target after a whole-fact miss.
		(define (assemble c g t fuel)
			(cond ((= fuel 0) (values #f t 0 #true))
				((assoc t g) => (λ (entry) (values (project (cdr entry)) #f (- fuel 1) #f)))
				(else
					(let ((a (conjunction c t)))
						(if (not (pair? a)) (values #f t (- fuel 1) (eq? a 'limit))
							(lets ((l missing fuel cut (assemble c g (cadr a) (- fuel 1))))
								(if missing (values #f missing fuel cut)
									(lets ((r missing fuel cut (assemble c g (caddr a) fuel)))
										(values (and r (list 'iand l r)) missing fuel cut)))))))))

		(define (run tgt s cases?)
			(lets ((e s (term-sexp s tgt)) (c (state-get s 'ctx)))
				(define (reject msg) (fail-at s 'tactic (string-append (if cases? "collect-or: " "collect: ") msg) #f))
				(define (shadowed? p)
					(if (pair? p) (any shadowed? p) (assq p (state-get s 'hyps))))
				(cond ((not (and (pair? e) (eq? (car e) 'wi))) (reject "expected an implication G -> T"))
					((> (weight e) 4096) (reject "formula too large; split the proof"))
					((has-meta? (caddr e)) (reject "unresolved target T; specify arguments with ! or prove the constraining premise first"))
					(else
						(lets ((g truncated (facts c (cadr e)))
								(p missing left cut (assemble c g (caddr e) 256)))
							(cond ((and missing (or truncated cut)) (reject "conjunction search limit reached; split the proof or project manually"))
								(missing
								(lets ((plan stop (if (has-meta? (cadr e)) (values #f #f)
										(disjunction (cadr e) (caddr e) (λ (x) #f)
											(λ (name) (and (not (shadowed? name)) (ctx-thm c name)))))))
									(cond ((and cases? plan) (elab-proof plan tgt '() #f s))
										((and cases? stop) (reject stop))
										(else (reject (string-append "not found in G: "
											(math-text (ctx-get c 'env) (elide 'fact missing))
											(if plan "; try (refine collect-or) or ,collect-or inside quasiquote" "")))))))
								((shadowed? p) (reject "projection theorem shadowed; rename the hypothesis"))
								(else (elab-proof p tgt '() #f s))))))))

		(define (collect tgt s) (run tgt s #f))
		(define (collect-or tgt s) (run tgt s #true))))
