# The proof form of proof files (core file), (proof STEP ... LAST), read bottom up:
#   (NAME #"T" TERM)   TERM is checked against T; NAME is then a hypothesis of the items after it
#   (NAME TERM)        the same with what TERM proves as T, which no tactic closes
#   LAST               the term for the conclusion
# A term is a refine term (core tactic), in which (by TACTIC ARG ... [:cert C]) proves a goal with no
# metavariable. An item is elaborated on its own: its metavariables are solved and its holes reported
# at its end, and the replay checker judges it with the items before as hypotheses. The proof of the
# declaration has a :let for each step, which the output takes as the term inlined (out mmu).
# When an item fails, those after it are elaborated still and every error is reported: a step with a T
# is a hypothesis all the same; any other step is dropped, and with it the errors of what mentions it.
# A name that is a variable, a hypothesis, a theorem or an earlier step already is an error: proofs
# are read by names, and nothing says which of the 2 is meant. The name keeps the meaning it had.
#
# A tactic is a procedure (GOAL CTX ARGS CERT) → (values PRE CERT): GOAL a statement as an
# S-expression, CTX an ff of hyps, the hypotheses and steps ((NAME STATEMENT) ...), vars, the
# binders of the declaration and its dummies, and env, the environment of (mm0 env); ARGS data, CERT
# the source's certificate or #false. PRE is a refine term that proves GOAL and leaves nothing open,
# or #false to give up, then the second value is why, a string, or #false. The CERT returned is the
# one given; with none given, one found, data that makes the next run need no search, or #false for a
# tactic that has none. The ?x of PRE are its own, not the source's. ya-lisp cannot catch an error: one
# in the procedure, or 1 value where it returns 2, ends the run with no word of the tactic or theorem

(define-library (core steps)
	(import (owl toplevel) (ya store) (mm0 env) (core error) (core context) (only (core text) msg) (core tactic) (core replay)
		(only (owl sexp) sexp-parser))
	(export prove-steps)
	(begin
		# --By

		(define (data? x) (or (symbol? x) (string? x) (integer? x) (boolean? x) (and (list? x) (all data? x))))

		# x is data that reads back from its text, so that a source can have it
		(define (readable? x)
			(and (data? x)
				(lets ((bs (string->bytes (sexp-text x))) (l r n v (sexp-parser '() bs 0 (λ (l r n v) (values l r n v)))))
					(and l (= n (length bs)) (equal? v x)))))

		# (PART) for a part of refine term x that only an elaborator or a procedure makes, else #false
		(define (foreign-part x)
			(cond
				((null? x) #f)
				((not (pair? x)) (if (data? x) #f (list x)))
				((or (not (list? x)) (memq (car x) '(:at :verb))) (list x))
				((eq? (car x) 'by) (any (λ (y) (if (data? y) #f (list y))) x))
				(else (any foreign-part x))))

		(define why-stale "in the source is stale")

		# pre, what tactic tac made with the source's certificate cert or with found, which the source
		# does not have, against tgt
		(define (close-with tac pre cert found tgt path s)
			(define (nested pre tgt path s) (fail-at s 'syntax "by is for the source" path))
			(lets ((r (elab-proof (at-desugar pre 'by) tgt path 'made (pipe s (state-put 'by nested) (state-put 'named empty) (state-put 'mnames empty))))
					(s2 (fold (λ (s2 k) (state-put s2 k (state-get s k))) (result-state r) '(by named mnames)))
					(left (- (length (state-get s2 'pending)) (length (state-get s 'pending)))))
				# a term that does not prove the goal, for a reason of kind
				(define (wrong kind message)
					(if cert
						(fail-at s2 'stale (msg "tactic " tac "'s certificate " why-stale ": its term " message) path 'tactic tac 'fixable #t)
						(fail-at s2 kind (msg "the term of tactic " tac " " message) path)))
				(cond
					((not (result-ok? r))
						(let ((e (result-value r)))
							(fail
								(if (and cert (not (eq? (error-kind e) 'fuel)))
									(pipe e (error-put 'kind 'stale) (error-put 'tactic tac) (error-put 'fixable #t)
										(error-put 'message (msg "tactic " tac "'s certificate " why-stale ": " (error-get e 'message))))
									(error-put e 'message (msg "the term of tactic " tac ": " (error-get e 'message))))
								s2)))
					((> left 0) (wrong 'tactic (msg "leaves " left " goal" (if (= left 1) "" "s"))))
					# nothing after it can solve them: they are in no goal, and their names are gone
					((let ((ms (node-metas s2 (list (result-value r))))) (and (pair? ms) ms))
						=> (λ (ms)
							(wrong 'unsolved (msg "leaves " (length ms) " metavariable" (if (= (length ms) 1) "" "s") " without a value: " (show-metas s2 (list (result-value r)) ms)))))
					(found
						(lets ((e s
									(state-error s2 'uncertified (msg "tactic " tac " found a certificate the source does not have") path
										(list 'tactic tac 'cert found 'fixable #t))))
							# the rest of the item may have more to say
							(ok (result-value r) (state-put s 'owed (cons e (state-get s 'owed))))))
					(else (ok (result-value r) s2)))))

		# (by TAC ARG ... [:cert CERT]) for goal, the closed statement of tgt, with tactic proc
		(define (close tac proc goal args cert tgt path s)
			(define (bad kind message . fields)
				(lets ((e s
							(state-error s kind (msg "tactic " tac " " message) path (append (list 'tactic tac 'fixable (eq? kind 'stale)) fields))))
					(fail e s)))
			(define ctx
				(list->ff
					(list
						(cons 'hyps (filter (λ (h) (not (eq? (car h) '_))) (state-get s 'facts)))
						(cons 'vars (map (λ (x) (car (get (state-get s 'vars) x #f))) (state-get s 'names)))
						(cons 'env (ctx-get (state-get s 'ctx) 'env)))))
			(lets ((pre found (proc goal ctx args cert)))
				(cond
					((not pre)
						(let ((why (if (string? found) (string-append ": " found) "")))
							(lets ((r (if cert (bad 'stale (msg "refuses its certificate, which " why-stale why)) (bad 'tactic (msg "gave up" why)))))
								# what it needs may be a step that failed
								(if (pair? (state-get s 'dropped)) (fail (error-put (result-value r) 'quiet #t) (result-state r)) r))))
					((foreign-part pre) => (λ (x) (bad 'tactic (msg "made no refine term: " (if (procedure? (car x)) "a procedure" (car x))))))
					((and cert (not found)) (bad 'stale (msg "takes no certificate: the one " why-stale)))
					((equal? cert found) (close-with tac pre cert #f tgt path s))
					((not (readable? found)) (bad 'tactic "found a certificate that is not data a source can have"))
					(cert (bad 'stale (msg "found another certificate: the one " why-stale) 'cert found))
					(else (close-with tac pre #f found tgt path s)))))

		# what proves (by TACTIC ...) with the tactics in scope, an ff of name → (UNIT . PROCEDURE)
		(define (close-by tactics pre tgt path s)
			(define env (ctx-get (state-get s 'ctx) 'env))
			(define call? (and (list? pre) (pair? (cdr pre)) (symbol? (cadr pre))))
			(define tac (and call? (cadr pre)))
			(define args (if call? (cddr pre) '()))
			(define given (memq ':cert args))
			(cond
				((not (state-get s 'stated)) (fail-at s 'syntax "by proves a stated goal: give the step its statement, (NAME #\"T\" TERM)" path))
				((or (assq 'by (state-get s 'hyps)) (env-thm env 'by)) (fail-at s 'syntax "by is a hypothesis or theorem here, and calls no tactic" path))
				((not call?) (fail-at s 'syntax "by takes a tactic by its name: (by TACTIC ARG ... [:cert C])" path))
				((not (get tactics tac #f)) (fail-at s 'unknown (msg "unknown tactic " tac) path))
				((and given (not (and (= (length given) 2) (cadr given)))) (fail-at s 'syntax ":cert takes 1 certificate, the last part of by" path))
				(else
					(lets ((goal metas s (renumber s tgt empty)))
						(if (has-meta? goal)
							(fail-at s 'unsolved
								(msg "state it first: the goal of " tac " is known here only as " (math-text env (elide 'goal goal))) path
								'metas (meta-notes s (renumbered metas)))
							(close tac (cdr (get tactics tac #f)) goal (take args (- (length args) (if given 2 0))) (and given (cadr given)) tgt path s))))))

		# --Items

		# s with tgt as its only goal and nothing left of other goals' proofs
		(define (on-goal s tgt)
			(lets ((s (pipe s
							(state-put 'assigned empty) (state-put 'info empty) (state-put 'haves empty) (state-put 'pending '()) (state-put 'next 1)
							(state-put 'msorts empty) (state-put 'mterms empty) (state-put 'named empty) (state-put 'mnames empty) (state-put 'calls '())
							(state-put 'goal tgt)))
					(g s (add-goal s 0 #f tgt '() #f (cons (map car (state-get s 'hyps)) '()))))
				(state-put s 'goals (list g))))

		# a dummy that has the name of a hypothesis or step, or is name, the step being made: a formula
		# that mentions one is not about it
		(define (captured s name)
			(find (λ (x) (or (eq? x name) (assq x (state-get s 'hyps)))) (map car (state-get s 'dummies))))

		(define (fail-captured s x)
			(fail-at s 'unknown-name (msg x " is a hypothesis or step, which no formula can mention: rename it or the variable") '()))

		# the statement text of step name: ok with (STATEMENT . TERM)
		(define (state-type text name s)
			(lets ((s (pipe s (state-put 'goal #f) (state-put 'step name))) (env (ctx-get (state-get s 'ctx) 'env)) (r (parse-formula s text #f)))
				(cond
					((string? r) (fail-at s 'syntax r '()))
					((string? (cdr r)) (fail-at s (car r) (cdr r) '()))
					((not (env-provable-path env (cadr r)))
						(fail-at s 'sort (msg "the statement has sort " (cadr r) ", which is not provable and has no coercion to a provable sort") '()))
					(else
						(lets ((e (fold (λ (e c) (list c e)) (car r) (env-provable-path env (cadr r))))
								(s (formula-dummies s (caddr r))) (x (captured s name)))
							(if x
								(fail-captured s x)
								(lets ((vars (ff-map (λ (_ bt) (cdr bt)) (state-get s 'vars)))
										(t st (build (state-get s 'S) (state-get s 'st) (state-get s 'ctx) e vars)))
									(ok (cons e t) (state-put s 'st st)))))))))

		# the item of step name, #false for the last: pre against tgt, whose statement is stmt, or #false
		# when pre gives it: ok with (PROOF STATEMENT)
		(define (prove-item name pre tgt stmt d s)
			(lets ((s (on-goal (pipe s (state-put 'step name) (state-put 'stated (if stmt #t #f))) tgt)) (part (foreign-part pre))
					(r (if part (fail-at s 'syntax (msg "not a proof term: " (car part)) '()) ((refine-term (at-desugar pre 'by)) s)))
					(r (if (result-ok? r) (extract (result-state r)) r)))
				(if (not (result-ok? r))
					r
					(lets ((s (result-state r)) (x (captured s name)) (stmt s (if stmt (values stmt s) (term-sexp s tgt)))
							(check (or x (replay (state-get s 'ctx) (list-ref d 2) (state-get s 'facts) stmt (state-get s 'dummies) (result-value r)))))
						(cond
							(x (fail-captured s x))
							((not (eq? check #t)) (fail-at s 'replay (string-append "the checker rejects the proof: " check) '()))
							(else (ok (list (result-value r) stmt) s)))))))

		# what name is already, so that no step can have it, or #false
		(define (meaning s name d)
			(cond
				((assq name (cadddr d)) "hypothesis")
				((or (assq name (state-get s 'hyps)) (memq name (state-get s 'dropped))) "step")
				((get (state-get s 'vars) name #f) "variable")
				((env-thm (ctx-get (state-get s 'ctx) 'env) name) "theorem")
				(else #f)))

		# (NAME _ TERM): a step whose statement `ya-prove fix` is to write
		(define (unstated? item) (and (= (length item) 3) (memq (cadr item) '(_ ?)) #t))

		# what is wrong with item as a step, or #false
		(define (step-problem s item d)
			(cond
				((not (and (list? item) (pair? item) (symbol? (car item)))) (msg "not a step, (NAME #\"T\" TERM) or (NAME TERM): " (elide 'item item)))
				((reserved-symbol? (car item)) (msg (car item) " cannot name a step"))
				((meaning s (car item) d) => (λ (what) (msg (car item) " is a " what " already")))
				((or (null? (cdr item)) (and (string? (cadr item)) (null? (cddr item)))) "the step has no term")
				((unstated? item) "the step has a hole for its statement")
				((and (pair? (cddr item)) (not (string? (cadr item)))) "the step's statement is not a formula #\"T\"")
				((and (pair? (cddr item)) (pair? (cdddr item))) "the step has more than 1 term")
				(else #f)))

		# whether data x mentions one of names
		(define (mentions? x names)
			(if (pair? x) (or (mentions? (car x) names) (mentions? (cdr x) names)) (and (symbol? x) (memq x names) #t)))

		# The fields of (core tactic)'s state a proof form has of its own:
		#   facts     ((NAME STATEMENT) ...), the hypotheses and steps of hyps as S-expressions
		#   dropped   the names of failed steps that are no hypotheses
		#   proofs    ((NAME . PROOF) ...) of the steps proved, newest first
		#   errors    newest first
		#   owed      errors of the item at hand it goes on after
		#   left      the fuel left when the item at hand began
		#   stated    whether the item at hand has a statement
		#   ended     whether the last item is proved

		# m of item k: (values VALUE S). When it fails VALUE is #false, its errors are in S, which else
		# is s, and the items after it have the fuel it had
		(define (try m k s)
			(lets ((S (state-get s 'S))
					(used (λ (s) (car ((store-stats S) (state-get s 'st)))))
					(before (used s))
					(mark st ((store-checkpoint S) (state-get s 'st)))
					(r (m (state-put s 'st st)))
					(s2 (result-state r)) (st (state-get s2 'st)) (left (state-get s 'left))
					(new (append (if (result-ok? r) '() (list (result-value r))) (state-get s2 'owed)))
					(errors (append (map (λ (e) (error-put e 'item k)) (filter (λ (e) (not (error-get e 'quiet))) new)) (state-get s 'errors))))
				(if (result-ok? r)
					(values (result-value r)
						(pipe s2 (state-put 'left (- left (- (used s2) before))) (state-put 'st ((store-commit S) st mark)) (state-put 'owed '()) (state-put 'errors errors)))
					(values #f
						(pipe s (state-put 'st ((store-set-fuel S) ((store-rollback S) st mark) left)) (state-put 'errors errors))))))

		(define (wrong message name . fields)
			(λ (s)
				(lets ((e s (state-error (pipe s (state-put 'goal #f) (state-put 'step name)) 'syntax message '() fields)))
					(fail e s))))

		# s after step item, the k-th of the proof of declaration d
		(define (run-step s item k d)
			(define name (and (pair? item) (symbol? (car item)) (not (reserved-symbol? (car item))) (car item)))
			# a name that clashes keeps the meaning it had
			(define (dropped s)
				(if (and name (not (meaning s name d))) (state-put s 'dropped (cons name (state-get s 'dropped))) s))
			(define (try-item pre tgt stmt s)
				(if (mentions? pre (state-get s 'dropped)) (values #f s) (try (λ (s) (prove-item name pre tgt stmt d s)) k s)))
			(define (added s tgt stmt proof)
				(pipe s
					(state-put 'hyps (append (state-get s 'hyps) (list (cons name tgt))))
					(state-put 'facts (append (state-get s 'facts) (list (list name stmt))))
					(state-put 'proofs (if proof (cons (cons name proof) (state-get s 'proofs)) (state-get s 'proofs)))))
			(let ((problem (step-problem s item d)))
				(cond
					(problem
						(lets ((_ s (try (wrong problem (and (pair? item) (symbol? (car item)) (car item)) 'fixable (and (list? item) (unstated? item))) k s)))
							(dropped s)))
					((pair? (cddr item))
						(lets ((type s (try (λ (s) (state-type (cadr item) name s)) k s)))
							(if type
								(lets ((r s (try-item (caddr item) (cdr type) (car type) s)))
									(added s (cdr type) (car type) (and r (car r))))
								(dropped s))))
					(else
						(lets ((m s (new-meta s #f #f)) (r s (try-item (cadr item) m #f s)))
							(if r
								(lets ((tgt st ((store-resolve (state-get s 'S)) (state-get s 'st) m)))
									(added (state-put s 'st st) tgt (cadr r) (car r)))
								(dropped s)))))))

		# a tactic for the proof form of items, the proof of declaration d, with fuel for all its items: ok
		# with the proof as extract gives it, but with a :let for each step, or fail with the first error,
		# the others in its field more
		(define (prove-steps items tactics d fuel)
			# r, the result of the last item, its error saying so when the item may be meant as a step
			(define (hint r item)
				(let ((e (result-value r)))
					(if (and (not (result-ok? r)) (eq? (error-kind e) 'unknown) (equal? (error-get e 'path) '(0)) (= (length item) 2))
						(fail (error-put e 'message (msg (error-get e 'message) "; if it is a step, the term for the conclusion is missing after it")) (result-state r))
						r)))
			(define (last-item item concl)
				(if (and (list? item) (pair? item) (pair? (cdr item)) (symbol? (car item)) (string? (cadr item)))
					(wrong "the last item is a step: a proof ends with the term for the conclusion" (car item))
					(λ (s)
						(if (mentions? item (state-get s 'dropped))
							(ok #f s)
							(hint (prove-item #f item concl (list-ref d 4) d s) item)))))
			(define proper? (list? items))
			(define names (append (map car (cadddr d)) (if proper? (map car (filter pair? items)) '())))
			(λ (s)
				(define concl (goal-target (car (state-get s 'goals))))
				(let loop ((items items) (k 0)
						(s
							(pipe s (state-put 'by (λ (pre tgt path s) (close-by tactics pre tgt path s))) (state-put 'facts (cadddr d))
								(state-put 'taken names)
								(state-put 'dropped '()) (state-put 'proofs '()) (state-put 'errors '()) (state-put 'owed '()) (state-put 'left fuel))))
					(if (and proper? (pair? items) (pair? (cdr items)))
						(loop (cdr items) (+ k 1) (run-step s (car items) k d))
						(lets ((r s
									(try
										(cond
											((not proper?) (wrong "a dot in a proof form: its items are a list" #f))
											((pair? items) (last-item (car items) concl))
											(else (wrong "a proof ends with the term for the conclusion" #f)))
										k s))
								(s (state-put s 'ended (pair? r))) (errors (reverse (state-get s 'errors))))
							(if (pair? errors)
								(fail (error-put (car errors) 'more (cdr errors)) s)
								(ok (fold (λ (p step) (list ':let (car step) (cdr step) p)) (car r) (state-get s 'proofs)) s)))))))))
