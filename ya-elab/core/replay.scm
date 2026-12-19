# The replay checker: an elaborated proof against its declaration by substitution and conversion
# only, no unification and no search, as mm0-c will check the MMU. A proof is
#   H                          a hypothesis of the declaration
#   (T (ARG ...) P ...)        axiom or theorem T at the arguments, the proofs of its hypotheses
#   (:conv E C P)              P proves the right side of conversion C, whose left side is E
# Arguments have the sorts of T's binders; a bound binder takes a bound variable

(define-library (core replay)
	(import (owl toplevel) (mm0 env) (core context) (core conv))
	(export replay dv-violation expr-deps)
	(begin
		(define (msg parts)
			(fold (λ (acc x) (string-append acc (if (string? x) x (list->string (render x '()))))) "" parts))

		# the variables of e as mm0-c counts them in a proof: a bound variable itself, a regular one
		# its dependencies, an application those of its arguments in regular positions; vars maps
		# the declaration's variable names to binders
		(define (expr-deps c vars e)
			(if (symbol? e)
				(let ((b (get vars e #f)))
					(cond
						((not b) '())
						((eq? (binder-kind b) 'bound) (list e))
						(else (binder-deps b))))
				(let ((d (env-term (ctx-get c 'env) (car e))))
					(fold
						(λ (acc bx) (if (eq? (binder-kind (car bx)) 'bound) acc (union acc (expr-deps c vars (cdr bx)))))
						'() (zip cons (term-args d) (cdr e))))))

		# a message when args for binders break a disjointness condition, as mm0-c checks them: a
		# bound binder's argument shares no variable with an earlier argument, a regular binder's with
		# that of an earlier bound binder it does not depend on; else #false. With no bound binder,
		# there is no condition
		(define (dv-violation c vars binders args)
			(and (any (λ (b) (eq? (binder-kind b) 'bound)) binders)
				(let loop ((bs binders) (as args) (seen '()))
					(if (null? bs)
						#f
						(lets ((b (car bs)) (d (expr-deps c vars (car as)))
								(clash (find
										(λ (s)
											(and
												(or (eq? (binder-kind b) 'bound)
													(and (eq? (binder-kind (car s)) 'bound) (not (memq (binder-name (car s)) (binder-deps b)))))
												(pair? (intersect (caddr s) d))))
										seen)))
							(if clash
								(msg (list "disjoint variables: " (binder-name b) " := " (car as) " and "
									(binder-name (car clash)) " := " (cadr clash) " share " (car (intersect (caddr clash) d))))
								(loop (cdr bs) (cdr as) (cons (list b (car as) d) seen))))))))

		# #true when proof proves concl from the binders args and hypotheses hyps in context c, with
		# the dummies ((NAME SORT) ...) as more bound variables, else a message
		(define (replay c args hyps concl dummies proof)
			(define all-vars (append args (map (λ (x) (list 'bound (car x) (cadr x) '())) dummies)))
			(define vars (fold (λ (ff b) (put ff (binder-name b) b)) empty all-vars))
			(define (dummy? v s) (let ((b (get vars v #f))) (and b (eq? (binder-kind b) 'bound) (eq? (binder-sort b) s))))
			(define env (ctx-get c 'env))
			(call/cc
				(λ (k)
					(define (fail . parts) (k (msg parts)))
					# the sort of term e, checking it is well formed → (values sort memo'); memo maps the
					# applications checked so far, by identity, to their sorts, as elaborated proofs share terms
					(define (sort-of e memo)
						(cond
							((symbol? e)
								(let ((b (get vars e #f)))
									(if b (values (binder-sort b) memo) (fail "unknown variable " e))))
							((get memo e #f) => (λ (s) (values s memo)))
							((not (and (pair? e) (list? e) (symbol? (car e)))) (fail "not a term: " e))
							(else
							(let ((d (env-term env (car e))))
								(if (not d) (fail "unknown term " (car e)))
								(if (not (= (length (cdr e)) (length (term-args d)))) (fail "wrong arity in " e))
								(let loop ((bs (term-args d)) (xs (cdr e)) (memo memo))
									(if (null? bs)
										(let ((s (car (term-ret d)))) (values s (put memo e s)))
										(lets ((s memo (sort-of (car xs) memo)))
											(if (not (eq? s (binder-sort (car bs)))) (fail "argument of the wrong sort in " e))
											(if (and (eq? (binder-kind (car bs)) 'bound) (not (bound-var? (car xs)))) (fail "not a bound variable in " e))
											(loop (cdr bs) (cdr xs) memo))))))))
					(define (bound-var? x)
						(and (symbol? x) (let ((b (get vars x #f))) (and b (eq? (binder-kind b) 'bound)))))
					# the statement p proves → (values statement memo'), memo as sort-of's and the proofs checked
					# so far, by identity, to their statements, as extract shares them
					(define (stmt p memo)
						(cond
							((and (pair? p) (get memo p #f)) => (λ (e) (values e memo)))
							((pair? p)
								(lets ((e memo (stmt-of p memo))) (values e (put memo p e))))
							(else (stmt-of p memo))))
					(define (stmt-of p memo)
						(cond
							((symbol? p)
								(let ((h (assq p hyps)))
									(if h (values (cadr h) memo) (fail "unknown hypothesis " p))))
							((not (and (pair? p) (list? p) (symbol? (car p)) (pair? (cdr p)))) (fail "not a proof: " p))
							((eq? (car p) ':conv)
								(if (not (= (length p) 4)) (fail "not a conversion proof: " p))
								(lets ((e (list-ref p 1)) (q (list-ref p 3)) (s (conv-sides c (list-ref p 2) dummy? (λ (e) (expr-deps c vars e))))
										(_ memo (sort-of e memo)))
									(cond
										((string? s) (fail s))
										((not (equal? (car s) e)) (fail "conversion from " (car s) ", not " e))
										(else
											(lets ((sq memo (stmt q memo)))
												(if (not (equal? (cdr s) sq)) (fail "conversion to " (cdr s) ", not the statement of " q))
												(values e memo))))))
							(else
								(let ((t (ctx-thm c (car p))))
									(if (not t) (fail "unknown theorem " (car p)))
									(if (not (list? (cadr p))) (fail "not an argument list: " (cadr p)))
									(if (not (= (length (cadr p)) (length (thm-args t)))) (fail "wrong number of arguments to " (car p)))
									(if (not (= (length (cddr p)) (length (thm-hyps t)))) (fail "wrong number of hypotheses to " (car p)))
									(lets ((sub memo
												(let loop ((bs (thm-args t)) (xs (cadr p)) (sub empty) (memo memo))
													(if (null? bs)
														(values sub memo)
														(lets ((b (car bs)) (x (car xs)) (s memo (sort-of x memo)))
															(if (not (eq? s (binder-sort b))) (fail "argument of the wrong sort to " (car p) ": " x))
															(if (and (eq? (binder-kind b) 'bound) (not (bound-var? x))) (fail "not a bound variable to " (car p) ": " x))
															(loop (cdr bs) (cdr xs) (put sub (binder-name b) x) memo)))))
											(dv (dv-violation c vars (thm-args t) (cadr p))))
										(if dv (fail dv " in " (car p)))
										(let loop ((hs (thm-hyps t)) (qs (cddr p)) (memo memo))
											(if (null? hs)
												(values (subst (thm-concl t) sub) memo)
												(lets ((sq memo (stmt (car qs) memo)))
													(if (not (equal? sq (subst (cadr (car hs)) sub)))
														(fail "hypothesis " (car (car hs)) " of " (car p) " does not match"))
													(loop (cdr hs) (cdr qs) memo)))))))))
					# as mm0-c's CMD_PROOF_DUMMY: a dummy's sort is neither strict nor free, at most 55
					# bound variables in all. A dummy may be named as a hypothesis: mm0-rs makes such
					# MMU and reads it, a name in a term being a variable
					(let loop ((bs all-vars) (seen empty))
						(cond
							((null? bs) #t)
							((get seen (binder-name (car bs)) #f) (fail "2 variables named " (binder-name (car bs))))
							((not (env-sort (ctx-get c 'env) (binder-sort (car bs)))) (fail "a dummy of an unknown sort: " (binder-name (car bs))))
							(else (loop (cdr bs) (put seen (binder-name (car bs)) #t)))))
					(for-each
						(λ (x)
							(let ((mods (env-sort (ctx-get c 'env) (cadr x))))
								(if (or (memq 'strict mods) (memq 'free mods)) (fail "dummy " (car x) " of the strict or free sort " (cadr x)))))
						dummies)
					(if (> (length (filter (λ (b) (eq? (binder-kind b) 'bound)) all-vars)) 55)
						(fail "more than 55 bound variables and dummies, past mm0-c's limit"))
					(lets ((s _ (stmt proof empty)))
						(if (equal? s concl) #t (fail "the proof proves " s))))))))
