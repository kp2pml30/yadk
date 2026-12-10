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
			(call/cc
				(λ (k)
					(define (fail . parts) (k (msg parts)))
					# the sort of term e, checking it is well formed
					(define (sort-of e)
						(cond
							((symbol? e)
								(let ((b (get vars e #f)))
									(if b (binder-sort b) (fail "unknown variable " e))))
							((not (and (pair? e) (list? e) (symbol? (car e)))) (fail "not a term: " e))
							(else
							(let ((d (env-term (ctx-get c 'env) (car e))))
								(if (not d) (fail "unknown term " (car e)))
								(if (not (= (length (cdr e)) (length (term-args d)))) (fail "wrong arity in " e))
								(for-each
									(λ (bx)
										(if (not (eq? (sort-of (cdr bx)) (binder-sort (car bx)))) (fail "argument of the wrong sort in " e))
										(if (and (eq? (binder-kind (car bx)) 'bound) (not (bound-var? (cdr bx)))) (fail "not a bound variable in " e)))
									(zip cons (term-args d) (cdr e)))
								(car (term-ret d))))))
					(define (bound-var? x)
						(and (symbol? x) (let ((b (get vars x #f))) (and b (eq? (binder-kind b) 'bound)))))
					(define (stmt p)
						(cond
							((symbol? p)
								(let ((h (assq p hyps)))
									(if h (cadr h) (fail "unknown hypothesis " p))))
							((not (and (pair? p) (list? p) (symbol? (car p)) (pair? (cdr p)))) (fail "not a proof: " p))
							((eq? (car p) ':conv)
								(if (not (= (length p) 4)) (fail "not a conversion proof: " p))
								(lets ((e (list-ref p 1)) (q (list-ref p 3)) (s (conv-sides c (list-ref p 2) dummy? (λ (e) (expr-deps c vars e)))))
									(sort-of e)
									(cond
										((string? s) (fail s))
										((not (equal? (car s) e)) (fail "conversion from " (car s) ", not " e))
										((not (equal? (cdr s) (stmt q))) (fail "conversion to " (cdr s) ", not the statement of " q))
										(else e))))
							(else
								(let ((t (ctx-thm c (car p))))
									(if (not t) (fail "unknown theorem " (car p)))
									(if (not (list? (cadr p))) (fail "not an argument list: " (cadr p)))
									(if (not (= (length (cadr p)) (length (thm-args t)))) (fail "wrong number of arguments to " (car p)))
									(if (not (= (length (cddr p)) (length (thm-hyps t)))) (fail "wrong number of hypotheses to " (car p)))
									(let ((sub (fold
												(λ (sub bx)
													(let ((b (car bx)) (x (cdr bx)))
														(if (not (eq? (sort-of x) (binder-sort b))) (fail "argument of the wrong sort to " (car p) ": " x))
														(if (and (eq? (binder-kind b) 'bound) (not (bound-var? x))) (fail "not a bound variable to " (car p) ": " x))
														(put sub (binder-name b) x)))
												empty (zip cons (thm-args t) (cadr p))))
												(dv (dv-violation c vars (thm-args t) (cadr p))))
										(if dv (fail dv " in " (car p)))
										(for-each
											(λ (hq)
												(if (not (equal? (stmt (cdr hq)) (subst (cadr (car hq)) sub)))
													(fail "hypothesis " (car (car hq)) " of " (car p) " does not match")))
											(zip cons (thm-hyps t) (cddr p)))
										(subst (thm-concl t) sub))))))
					# as mm0-c's CMD_PROOF_DUMMY: a dummy's sort is neither strict nor free, at most 55
					# bound variables in all, and no dummy is named as a hypothesis
					(let loop ((bs all-vars) (seen empty))
						(cond
							((null? bs) #t)
							((get seen (binder-name (car bs)) #f) (fail "2 variables named " (binder-name (car bs))))
							((not (env-sort (ctx-get c 'env) (binder-sort (car bs)))) (fail "a dummy of an unknown sort: " (binder-name (car bs))))
							(else (loop (cdr bs) (put seen (binder-name (car bs)) #t)))))
					(for-each
						(λ (x)
							(let ((mods (env-sort (ctx-get c 'env) (cadr x))))
								(if (or (memq 'strict mods) (memq 'free mods)) (fail "dummy " (car x) " of the strict or free sort " (cadr x)))
								(if (assq (car x) hyps) (fail "dummy " (car x) " is named as a hypothesis"))))
						dummies)
					(if (> (length (filter (λ (b) (eq? (binder-kind b) 'bound)) all-vars)) 55)
						(fail "more than 55 bound variables and dummies, past mm0-c's limit"))
					(let ((s (stmt proof)))
						(if (equal? s concl) #t (fail "the proof proves " s))))))))
