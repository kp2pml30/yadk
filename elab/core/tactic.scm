# Tactics (OWL-frontend.md OF3.3, revised: no monad framework). A tactic is a procedure from a state
# to a result: (ok VALUE STATE) or (fail ERROR STATE). The state is a value, an ff of
#   S st          the store and its newest state
#   ctx           the context of (core context)
#   decl file line   the declaration being elaborated and where its form is
#   names vars    the binders: names in order, name → (BINDER . LVAR)
#   hyps          ((NAME . TERM) ...) in order, the declaration's and those of have
#   goals         ((ID NAME TARGET PATH HOLE) ...), the first is worked on; NAME is #false, ?x or
#                 ?; HOLE whether the proof term wrote it (_ ?x ?)
#   pending       goals made by the current refine, newest first
#   next          the next goal id
#   info          goal id → (GOAL HYPS INSIDE), every goal made: HYPS the names of the hypotheses
#                 it may use, INSIDE ((NAME . ID) ...) the haves and bys whose proofs hold it: NAME
#                 #false for a by, ID the goal of the whole proof
#   assigned      goal id → proof node
#   haves         hypothesis name → the goal id proving it
#   msorts named mnames   metavariable term → sort; ?x → its metavariable; index → ?x
#   mterms        index → metavariable term
#   calls         ((WHAT TERM ...) ...), newest first: what metavariables were made for, WHAT a theorem,
#                 TERMs its arguments, or a procedure that gives a text
#   trace         tactic frames, innermost first
#   silent        whether nobody reads the errors, as in a job (core thm-jobs): they have a kind only, for to print
#                 the terms can take longer than the proof
#   extra         refine-extra-args, or #false
#   steps0        the store's unification steps when the declaration began
#   proof goal    the term refine works on and the goal it is for, for errors
#   scope         that goal's (HYPS . INSIDE), which the goals refine makes take
#   shared        the parts of its term refine has proved: part → ((TARGET . NODE) ...)
#   unbound       the metavariables elab-proof has made that were unbound when last looked at
#   step          the step of a proof form being proved (core steps), the first of an error's path, or
#                 #false
#   taken         names of a proof form that no auxN takes, #false in other proofs
#   by            what proves a (by TACTIC ...) of a proof form: PRE TARGET PATH STATE → a result with a
#                 proof node; #false in other proofs, whose terms have no such part
# A failed result keeps the newest store state, so a caller can roll back to a checkpoint: an old
# state is a valid value, but the store it names has moved on (E8.4: the C store rejects it).
# Proof nodes, until extract makes the proof of the declaration: (goal ID), (hyp NAME),
# (app THM ARGS PROOFS PATH), (conv TARGET TYPE NODE) where NODE proves TYPE and refine unified
# TYPE with TARGET

(define-library (core tactic)
	(import (owl toplevel) (only (owl function) bytecode?) (ya store) (mm0 env) (mm0 lex) (mm0 math)
		(core error) (core context) (core conv) (core replay))
	(export
		start-state lisp-state state-get state-put parse-formula formula-dummies elab-term have-term proof-metas node-metas show-metas meta-notes
		result-ok? result-value result-state ok fail fail-at state-error
		tac-return tac-bind tac-then tac-orelse tac-fail
		focus traced get-goals have refine refine-term at-desugar elab-proof new-meta by name-dummies
		add-goal goal-id goal-target
		extract term-sexp has-meta? renumber renumbered)
	(begin
		(define (state-get s k) (get s k #f))
		(define (state-put s k v) (put s k v))
		(define (with-st s st) (put s 'st st))

		(define-record-type result
			(make-result ok value state)
			result?
			(ok result-ok?)
			(value result-value)
			(state result-state))

		(define (ok v s) (make-result #t v s))
		(define (fail e s) (make-result #f e s))

		(define (msg . parts)
			(fold (λ (acc x) (string-append acc (if (string? x) x (list->string (render x '()))))) "" parts))

		# how many arguments procedure f takes, #false if that is not fixed or f has another form than this: its bytecode is f
		# or in field 1, at most 2 deep, and starts with opcode 60 and the number, 1 more for the continuation
		(define (arity f)
			(let loop ((f f) (steps 2))
				(cond
					((bytecode? f) (and (eq? (ref f 0) 60) (> (ref f 1) 0) (- (ref f 1) 1)))
					((and (> steps 0) (procedure? f)) (loop (ref f 1) (- steps 1)))
					(else #f))))

		# --State

		(define (goal-id g) (car g))
		(define (goal-name g) (cadr g))
		(define (goal-target g) (caddr g))
		(define (goal-path g) (cadddr g))
		(define (goal-hole? g) (list-ref g 4))

		# goal ID made, with the hypotheses scope (HYPS . INSIDE) gives it: (values goal s)
		(define (add-goal s id name tgt path hole scope)
			(let ((g (list id name tgt path hole)))
				(values g (put s 'info (put (state-get s 'info) id (list g (car scope) (cdr scope)))))))

		(define (goal-scope s id) (let ((x (get (state-get s 'info) id #f))) (cons (cadr x) (caddr x))))

		# a state for proving concl from binders and hyps ((NAME EXPR) ...), all S-expressions
		(define (start-state S st ctx decl file line binders hyps concl extra)
			(lets ((vars st (binder-vars S st binders (store-lvar S)))
					(hterms st (build-list S st ctx (map cadr hyps) vars))
					(cterm st (build S st ctx concl vars))
					(steps0 (car ((store-stats S) st)))
					(s (list->ff
						(list
							(cons 'S S) (cons 'st st) (cons 'ctx ctx) (cons 'decl decl) (cons 'file file) (cons 'line line)
							(cons 'names (map binder-name binders))
							(cons 'vars (fold (λ (ff b) (put ff (binder-name b) (cons b (get vars (binder-name b) #f)))) empty binders))
							(cons 'hyps (zip cons (map car hyps) hterms))
							(cons 'pending '()) (cons 'next 1) (cons 'info empty)
							(cons 'assigned empty) (cons 'haves empty)
							(cons 'msorts empty) (cons 'named empty) (cons 'mnames empty)
							(cons 'trace '()) (cons 'extra extra) (cons 'steps0 steps0)
							(cons 'proof #f) (cons 'goal cterm) (cons 'scope #f) (cons 'dummies '()))))
					(g s (add-goal s 0 #f cterm '() #f (cons (map car hyps) '()))))
				(put s 'goals (list g))))

		# a state with no declaration and no goals, for Lisp a file runs between declarations
		(define (lisp-state S st ctx file)
			(list->ff
				(list
					(cons 'S S) (cons 'st st) (cons 'ctx ctx) (cons 'decl #f) (cons 'file file) (cons 'line #f)
					(cons 'names '()) (cons 'vars empty) (cons 'hyps '()) (cons 'goals '()) (cons 'pending '()) (cons 'next 1)
					(cons 'info empty) (cons 'assigned empty) (cons 'haves empty) (cons 'msorts empty) (cons 'named empty) (cons 'mnames empty)
					(cons 'trace '()) (cons 'extra #f) (cons 'steps0 (car ((store-stats S) st)))
					(cons 'proof #f) (cons 'goal #f) (cons 'scope #f) (cons 'dummies '()))))

		# term t resolved, as an S-expression
		(define (term-sexp s t)
			(lets ((S (state-get s 'S)) (r st ((store-resolve S) (state-get s 'st) t)))
				(values
					(unbuild S st (state-get s 'ctx) r (state-get s 'names) (λ (i) (get (state-get s 'mnames) i #f)))
					(with-st s st))))

		(define (env-of s) (ctx-get (state-get s 'ctx) 'env))
		(define (math s e) (math-text (env-of s) e))

		(define (steps s) (- (car ((store-stats (state-get s 'S)) (state-get s 'st))) (state-get s 'steps0)))

		# path in the proof term of s, after the step the term is of
		(define (step-path s path)
			(let ((step (state-get s 'step))) (if step (cons step (or path '())) path)))

		# the name of a hypothesis that a term of s took for a new dummy, as the text an error ends with
		(define (taken-hyp s)
			(let ((x (find (λ (x) (assq x (state-get s 'hyps))) (map car (state-get s 'dummies)))))
				(if x
					(msg "; " x " is a hypothesis, and a term here takes it for a new bound variable: "
						"(!! THEOREM ARG ...) has the bound arguments first, (! THEOREM ARG ...) all term arguments")
					"")))

		(define (silent? s) (state-get s 'silent))

		# an error with where it happened: the goal, the hypotheses, the trace and the fuel used
		(define (full-error s kind message path fields)
			(lets ((goal s (if (state-get s 'goal) (term-sexp s (state-get s 'goal)) (values #f s)))
					(hyps (map (λ (h) (list (car h) (math s (unbuild (state-get s 'S) (state-get s 'st) (state-get s 'ctx) (cdr h) (state-get s 'names) (λ (i) #f)))))
							(state-get s 'hyps))))
				(values
					(make-error* kind (if (eq? kind 'unknown-name) message (string-append message (taken-hyp s)))
						(append
							(list
								'file (state-get s 'file) 'line (state-get s 'line) 'decl (state-get s 'decl)
								'path (step-path s path)
								'proof (and (state-get s 'proof) path (marked-proof (state-get s 'proof) path))
								'goal (and goal (math s (elide 'goal goal)))
								'hyps (if (null? hyps) #f hyps)
								'trace (reverse (state-get s 'trace))
								'fuel (steps s))
							fields))
					s)))

		(define (state-error s kind message path fields)
			(if (silent? s) (values (make-error* kind message '()) s) (full-error s kind message path fields)))

		(define (fail-at s kind message path . fields)
			(lets ((e s (state-error s kind message path fields)))
				(fail e s)))

		# --Combinators

		(define (tac-return v) (λ (s) (ok v s)))

		(define (tac-bind m f)
			(λ (s)
				(let ((r (m s)))
					(if (result-ok? r) ((f (result-value r)) (result-state r)) r))))

		# each tactic in turn, the value of the last
		(define (tac-then . ms)
			(λ (s)
				(let loop ((ms ms) (r (ok #t s)))
					(if (or (null? ms) (not (result-ok? r))) r (loop (cdr ms) ((car ms) (result-state r)))))))

		# m, or n from the state before m when m fails: the store rolls back to a checkpoint
		(define (tac-orelse m n)
			(λ (s)
				(lets ((S (state-get s 'S)) (mark st ((store-checkpoint S) (state-get s 'st)))
						(r (m (with-st s st))))
					(if (result-ok? r)
						(let ((s2 (result-state r)))
							(ok (result-value r) (with-st s2 ((store-commit S) (state-get s2 'st) mark))))
						(n (with-st s ((store-rollback S) (state-get (result-state r) 'st) mark)))))))

		(define (tac-fail message) (λ (s) (fail-at s 'tactic message #f)))

		# m with frame pushed on the trace
		(define (traced frame m)
			(λ (s)
				(let ((r (m (put s 'trace (cons frame (state-get s 'trace))))))
					((if (result-ok? r) ok fail) (result-value r) (put (result-state r) 'trace (state-get s 'trace))))))

		# m on the first goal alone; the other goals come back after the goals m leaves
		(define (focus m)
			(λ (s)
				(let ((goals (state-get s 'goals)))
					(if (null? goals)
						(fail-at s 'tactic "focus: no goals" #f)
						(let ((r (m (put s 'goals (list (car goals))))))
							(if (result-ok? r)
								(let ((s2 (result-state r)))
									(ok (result-value r) (put s2 'goals (append (state-get s2 'goals) (cdr goals)))))
								r))))))

		# the goals as ((NAME-OR-ID . MATH) ...)
		(define get-goals
			(λ (s)
				(let loop ((gs (state-get s 'goals)) (out '()) (s s))
					(if (null? gs)
						(ok (reverse out) s)
						(lets ((g (car gs)) (e s (term-sexp s (goal-target g))))
							(loop (cdr gs) (cons (cons (or (goal-name g) (goal-id g)) (math s e)) out) s))))))

		# --Terms

		# what the metavariables of s were made for
		(define (add-call s what terms) (put s 'calls (cons (cons what terms) (or (state-get s 'calls) '()))))

		(define (arg-text head i) (msg "argument " (binder-name (list-ref (thm-args head) i)) " of "))

		# what metavariables ms, ((INDEX . NAME) ...), stand for, as far as s knows, in the order of their
		# indices: ("NAME: argument x of ax_gen" ...), or #false
		(define (meta-notes s ms)
			(define (index t terms)
				(let loop ((ts terms) (i 0)) (cond ((null? ts) #f) ((eq? (car ts) t) i) (else (loop (cdr ts) (+ i 1))))))
			(define (note m)
				(lets ((t (get (or (state-get s 'mterms) empty) (car m) #f))
						(call (and t (find (λ (c) (index t (cdr c))) (or (state-get s 'calls) '())))))
					(cond
						((not call) #f)
						((procedure? (car call)) (msg (cdr m) ": " ((car call))))
						(else (msg (cdr m) ": " (arg-text (ctx-thm (state-get s 'ctx) (car call)) (index t (cdr call))) (car call))))))
			(let ((notes (filter (λ (x) x) (map note (sort (λ (a b) (< (car a) (car b))) ms)))))
				(and (pair? notes) notes)))

		# those that renumber has numbered in metas, for meta-notes
		(define (renumbered metas)
			(map (λ (x) (cons (car x) (string->symbol (string-append "?_" (number->string (cdr x) 10))))) (ff->list metas)))

		# the metavariables that expressions es show by their index, ?N, for meta-notes. A name of the source
		# is none
		(define (shown-metas s es)
			(define (index x) (and (meta-symbol? x) (not (get (state-get s 'named) x #f)) (let ((s (symbol->string x))) (string->number (substring s 1 (string-length s)) 10))))
			(define (walk e ff)
				(cond
					((pair? e) (fold (λ (ff x) (walk x ff)) ff (cdr e)))
					((index e) => (λ (i) (put ff i e)))
					(else ff)))
			(ff->list (fold (λ (ff e) (walk e ff)) empty es)))

		(define (new-meta s sort name)
			(lets ((S (state-get s 'S)) (m st ((store-fresh S) (state-get s 'st)))
					(i (lets ((k x as ((store-view S) st m))) x))
					(s (pipe (with-st s st) (put 'msorts (put (state-get s 'msorts) m sort)) (put 'mterms (put (or (state-get s 'mterms) empty) i m)))))
				(values m
					(if name
						(pipe s
							(put 'named (put (state-get s 'named) name m))
							(put 'mnames (put (state-get s 'mnames) i name)))
						s))))


		# a new dummy variable of the declaration: (values term s), a bound variable after the binders
		(define (new-dummy s name sort)
			(lets ((S (state-get s 'S)) (names (state-get s 'names))
					(t st ((store-lvar S) (state-get s 'st) (length names)))
					(b (list 'bound name sort '())))
				(values t
					(pipe (with-st s st)
						(put 'names (append names (list name)))
						(put 'vars (put (state-get s 'vars) name (cons b t)))
						(put 'dummies (append (state-get s 'dummies) (list (list name sort))))))))

		# whether a dummy can be named x: the output has the name as MM0 reads it
		(define (identifier? x)
			(let ((cs (string->list (symbol->string x))))
				(and (pair? cs) (ident-start? (car cs)) (all ident-rest? (cdr cs)))))

		(define (fail-identifier s x path)
			(fail-at s 'unknown-name (msg "a dummy cannot be named " x ", which is no MM0 identifier") path))

		# auxN, the first N from 1 that names no variable and is not in the field taken
		(define (fresh-name s)
			(let loop ((n 1))
				(let ((x (string->symbol (string-append "aux" (number->string n 10)))))
					(if (or (get (state-get s 'vars) x #f) (memq x (or (state-get s 'taken) '()))) (loop (+ n 1)) x))))

		# f folded over the applications and conversions of the proofs of nodes ns, each before its parts.
		# within: the haves whose proofs are being walked; a have reached again is a cycle extract
		# reports
		(define (fold-proof f acc s ns)
			(define (node n acc within)
				(case (car n)
					((goal) (let ((p (get (state-get s 'assigned) (cadr n) #f))) (if p (node p acc within) acc)))
					((app) (fold (λ (acc p) (node p acc within)) (f n acc) (cadddr n)))
					((conv) (node (cadddr n) (f n acc) within))
					((hyp)
						(let ((id (get (state-get s 'haves) (cadr n) #f)))
							(if (and id (not (memq (cadr n) within))) (node (list 'goal id) acc (cons (cadr n) within)) acc)))
					(else acc)))
			(fold (λ (acc n) (node n acc '())) acc ns))

		# the metavariables that proof nodes ns mention and the store has not bound, in the order they
		# were made: ((META . SORT) ...), SORT #false when not known: a side of a conv does not say it, an
		# argument does
		(define (node-metas s ns)
			(define S (state-get s 'S))
			(define ctx (state-get s 'ctx))
			(define env (env-of s))
			# acc: (FOUND . SEEN), FOUND meta index → (META . SORT), SEEN the app terms walked already:
			# store terms are shared, and what a term holds does not depend on where it is
			(define (term t sort acc)
				(lets ((t ((store-deref S) (state-get s 'st) t)) (kind x args ((store-view S) (state-get s 'st) t)) (found (car acc)))
					(case kind
						((meta)
							(let ((old (get found x #f)))
								(if (and old (cdr old)) acc (cons (put found x (cons t (or (get (state-get s 'msorts) t #f) sort))) (cdr acc)))))
						((app)
							(if (get (cdr acc) t #f)
								acc
								(let ((d (env-term env (ctx-name ctx x))))
									(fold (λ (acc bx) (term (cdr bx) (binder-sort (car bx)) acc))
										(cons found (put (cdr acc) t #t))
										(zip cons (term-args d) args)))))
						(else acc))))
			(define (node n acc)
				(if (eq? (car n) 'conv)
					(term (caddr n) #f (term (cadr n) #f acc))
					(fold (λ (acc bx) (term (cdr bx) (binder-sort (car bx)) acc)) acc (zip cons (thm-args (ctx-thm ctx (cadr n))) (caddr n)))))
			(map cdr (sort (λ (a b) (< (car a) (car b))) (ff->list (car (fold-proof node (cons empty empty) s ns))))))

		# those of the proof so far
		(define (proof-metas s) (node-metas s (list '(goal 0))))

		# the sort of each of metavariables ms and what it is for in the proofs of nodes ns, the first
		# argument that it is, else the first that mentions it: "set (argument x of ax_gen), ..."
		(define (show-metas s ns ms)
			(define (deref t) ((store-deref (state-get s 'S)) (state-get s 'st) t))
			(define apps (reverse (fold-proof (λ (n acc) (if (eq? (car n) 'app) (cons n acc) acc)) '() s ns)))
			(define args
				(foldr append '()
					(map (λ (n) (zip (λ (b t) (cons (msg "argument " (binder-name b) " of " (cadr n)) t)) (thm-args (ctx-thm (state-get s 'ctx) (cadr n))) (caddr n)))
						apps)))
			(define (mentions-meta? m) (λ (a) (assq m (node-metas s (list (list 'conv (cdr a) (cdr a) '(term)))))))
			(define (place m)
				(cond
					((find (λ (a) (eq? (deref (cdr a)) m)) args) => (λ (a) (msg " (" (car a) ")")))
					((find (mentions-meta? m) args) => (λ (a) (msg " (in " (car a) ")")))
					(else "")))
			(fold (λ (acc m) (msg acc (if (equal? acc "") "" ", ") (or (cdr m) "unknown sort") (place (car m)))) "" ms))

		# goal ids ids and those of the haves and bys whose proofs hold an open goal
		(define (open-proofs s ids)
			(define (add ids h) (if (memv (cdr h) ids) ids (cons (cdr h) ids)))
			(ff-fold (λ (ids id x) (if (get (state-get s 'assigned) id #f) ids (fold add ids (caddr x))))
				ids (state-get s 'info)))

		# m, then the metavariables that the proof so far mentions and the store has not bound become
		# new dummies with these names, in the order they were made; of metavariables unified with each
		# other the one the store kept counts. The proof so far is that of goal 0 and of the haves and
		# bys open before or after m: goal 0's may not reach those
		(define (name-dummies names m)
			(define (dummies? s sort) (let ((mods (env-sort (env-of s) sort))) (not (or (memq 'strict mods) (memq 'free mods)))))
			(define (twice xs) (and (pair? xs) (if (memq (car xs) (cdr xs)) (car xs) (twice (cdr xs)))))
			(define (name-metas s ms)
				(fold (λ (s p)
						(lets ((t s (new-dummy s (car p) (cddr p))) (r st ((store-unify (state-get s 'S)) (state-get s 'st) (cadr p) t)))
							(with-st s st)))
					s (zip cons names ms)))
			(λ (s)
				(let ((ids (open-proofs s '(0))))
					((tac-then m
						(λ (s)
							(define ns (map (λ (id) (list 'goal id)) (open-proofs s ids)))
							(define ms (node-metas s ns))
							(define (wrong kind why)
								(fail-at s kind
									(msg "with-dummies: " why "the names are " names ", and the metavariables left are "
										(length ms) (if (null? ms) "" (msg ": " (show-metas s ns ms)))) #f))
							(cond
								((not (and (list? names) (all symbol? names))) (wrong 'syntax "not a list of names; "))
								((find reserved-symbol? names) => (λ (x) (wrong 'syntax (msg x " cannot name a dummy; "))))
								((find (λ (x) (not (identifier? x))) names) => (λ (x) (wrong 'syntax (msg x " is no MM0 identifier; "))))
								((find (λ (x) (get (state-get s 'vars) x #f)) names) => (λ (x) (wrong 'syntax (msg x " is a variable in scope already; "))))
								((twice names) => (λ (x) (wrong 'syntax (msg x " is there twice; "))))
								((not (= (length names) (length ms))) (wrong 'unsolved ""))
								# new-dummy needs a sort; no proof is known that comes here without
								((not (all cdr ms)) (wrong 'unsolved "a sort is not known; "))
								((find (λ (m) (not (dummies? s (cdr m)))) ms) => (λ (m) (wrong 'unsolved (msg "sort " (cdr m) " has no dummies; "))))
								(else (ok #t (name-metas s ms))))))
						s))))

		# math string → (EXPR SORT NEW), a message, or (unknown-name . MESSAGE). As in mm0-rs, a name
		# that is no variable, term or notation is a new dummy, NEW lists them as (NAME SORT): its sort
		# is the 1 sort that makes the formula parse, of a result that coerces to want unless want is
		# #false; a name whose sort cannot have dummies is an unknown name. A hypothesis' name in a term
		# is a dummy too, as in mm0-rs (R2.2-zf.1a's seq_indBase)
		(define (parse-formula s text want)
			(lets ((env (env-of s))
					(bv (list->bytevector (string->bytes text)))
					(toks atoms (math-tokens bv 0 (bytevector-length bv) (env-delims env) empty-atoms))
					(mctx (ff-fold (λ (ff name bt) (put ff name (cons (binder-kind (car bt)) (binder-sort (car bt))))) empty (state-get s 'vars)))
					(sorts (if want
							(car (env-names env))
							(filter (λ (x) (let ((m (env-sort env x))) (not (or (memq 'strict m) (memq 'free m))))) (car (env-names env))))))
				# (EXPR SORT) or (fail AT MESSAGE)
				(define (try mctx)
					(call/cc
						(λ (k)
							(lets ((e es (parse-math env mctx toks (bytevector-length bv) (λ (kind at message) (k (list 'fail at message))))))
								(list e es)))))
				(define (unknown? r)
					(let ((m (caddr r)) (p "unknown token "))
						(and (>= (string-length m) (string-length p)) (equal? (substring m 0 (string-length p)) p))))
				(define (name-at at)
					(let ((t (find (λ (t) (eq? (cdr t) at)) toks)))
						(and t (not (env-prefix env (car t))) (not (env-infix env (car t))) (identifier? (car t)) (car t))))
				# x at offset at as a dummy of sort so parses, or fails only at a later unknown name
				(define (fits? mctx x at so)
					(let ((r (try (put mctx x (cons 'dummy so)))))
						(if (eq? (car r) 'fail)
							(and (unknown? r) (> (cadr r) at))
							(or (not want) (env-coercion env (cadr r) want)))))
				(define (unknown x message)
					(cons 'unknown-name (string-append "formula " text ": " (symbol->string x) message)))
				(let loop ((mctx mctx) (new '()))
					(let ((r (try mctx)))
						(if (not (eq? (car r) 'fail))
							(append r (list (reverse new)))
							(lets ((x (and (unknown? r) (name-at (cadr r))))
									(fits (if x (filter (λ (so) (fits? mctx x (cadr r) so)) sorts) '()))
									(mods (and (= (length fits) 1) (env-sort env (car fits)))))
								(cond
									((not x) (string-append "formula " text ": " (caddr r)))
									((and mods (or (memq 'strict mods) (memq 'free mods)))
										(unknown x (string-append " is no variable or term, and the sort " (symbol->string (car fits)) " has no dummies")))
									(mods (loop (put mctx x (cons 'dummy (car fits))) (cons (list x (car fits)) new)))
									(else
										(string-append "formula " text ": " (symbol->string x) " is no variable, and "
											(if (null? fits) "no sort fits it as a dummy" "more than 1 sort fits it as a dummy"))))))))))

		# the dummies of a parsed formula's NEW added to s
		(define (formula-dummies s new)
			(fold (λ (s x) (if (get (state-get s 'vars) (car x) #f) s (lets ((t s (new-dummy s (car x) (cadr x)))) s))) s new))

		# the term pre-expression pre of the given sort at path; ok with a store term
		(define (elab-term pre sort bound path s)
			(define ctx (state-get s 'ctx))
			(define (var-sort x) (let ((v (get (state-get s 'vars) x #f))) (and v (binder-sort (car v)))))
			(define (sorted e esort s)
				(let ((path-c (env-coercion (env-of s) esort sort)))
					(if (not path-c)
						(fail-at s 'sort (msg "expected sort " sort ", found " esort) path)
						(lets ((t st (build (state-get s 'S) (state-get s 'st) ctx
										(fold (λ (e c) (list c e)) e path-c)
										(ff-fold (λ (ff name bt) (put ff name (cdr bt))) empty (state-get s 'vars)))))
							(ok t (with-st s st))))))
			(cond
				# a hole at a bound position, as in MM1, must become a bound variable by the end
				((memq pre '(_ ?))
					(lets ((m s (new-meta s sort #f)) (at (step-path s path)))
						(ok m (add-call s (λ () (msg "the " pre " at " (show-path at))) (list m)))))
				((meta-symbol? pre)
					(let ((m (get (state-get s 'named) pre #f)))
						(cond
							((not m) (lets ((m s (new-meta s sort pre))) (ok m s)))
							((eq? (get (state-get s 'msorts) m #f) sort) (ok m s))
							(else (fail-at s 'sort (msg pre " has sort " (get (state-get s 'msorts) m #f) ", not " sort) path)))))
				# (:dummy NAME DSORT), MM1's dummy!: the dummy NAME of DSORT, made at its first use
				((and (pair? pre) (eq? (car pre) ':dummy))
					(let ((name (cadr pre)) (dsort (caddr pre)))
						(cond
							((and bound (not (eq? dsort sort)))
								(fail-at s 'sort (msg "the dummy " name " has sort " dsort ", not " sort) path))
							((member (list name dsort) (state-get s 'dummies))
								(sorted name dsort s))
							((get (state-get s 'vars) name #f)
								(fail-at s 'unknown-name (msg "dummy " name ": a variable has this name, which MM1 would shadow") path))
							((not (identifier? name)) (fail-identifier s name path))
							((let ((mods (env-sort (env-of s) dsort))) (or (not mods) (memq 'strict mods) (memq 'free mods)))
								(fail-at s 'unknown-name (msg "dummy " name ": the sort " dsort " has no dummies") path))
							(else (lets ((t s (new-dummy s name dsort))) (sorted name dsort s))))))
				# a name that is no variable is a new dummy of the sort asked for, as in mm0-rs, where a
				# bound position does not look at terms; mm0-c has no dummies of strict or free sorts
				((and (symbol? pre) (not (var-sort pre)) (or bound (not (env-term (env-of s) pre))))
					(let ((mods (env-sort (env-of s) sort)))
						(cond
							((not (or (memq 'strict mods) (memq 'free mods)))
								(if (identifier? pre) (lets ((t s (new-dummy s pre sort))) (ok t s)) (fail-identifier s pre path)))
							((ctx-thm ctx pre)
								(fail-at s 'unknown-name (msg pre " is a theorem, where a term of sort " sort " is expected") path))
							(else
								(fail-at s 'unknown-name (msg "unknown name " pre ": no variable or term, and the sort " sort " has no dummies") path)))))
				((and bound (not (and (symbol? pre) (let ((v (get (state-get s 'vars) pre #f))) (and v (eq? (binder-kind (car v)) 'bound))))))
					(fail-at s 'sort (msg "expected a bound variable of sort " sort ", not " (elide 'term pre)) path))
				((symbol? pre)
					(let ((vs (var-sort pre)))
						(if vs (sorted pre vs s) (elab-term (list pre) sort bound path s))))
				((string? pre)
					(let ((r (parse-formula s pre sort)))
						(cond
							((string? r) (fail-at s 'syntax r path))
							((string? (cdr r)) (fail-at s (car r) (cdr r) path))
							(else (sorted (car r) (cadr r) (formula-dummies s (caddr r)))))))
				((and (pair? pre) (symbol? (car pre)) (env-term (env-of s) (car pre)))
					=> (λ (d)
						(let loop ((bs (term-args d)) (as (cdr pre)) (i 1) (out '()) (s s))
							(cond
								((null? bs)
									(if (pair? as)
										(fail-at s 'arity (msg "too many arguments to " (car pre)) (append path (list i)))
										(lets ((t st ((store-app (state-get s 'S)) (state-get s 'st) (ctx-head ctx (car pre)) (reverse out)))
												(s (with-st s st))
												(rs (car (term-ret d))))
											(if (eq? rs sort)
												(ok t s)
												(let ((cp (env-coercion (env-of s) rs sort)))
													(if (not cp)
														(fail-at s 'sort (msg "expected sort " sort ", found " rs) path)
														(let coe ((cs cp) (t t) (s s))
															(if (null? cs)
																(ok t s)
																(lets ((t st ((store-app (state-get s 'S)) (state-get s 'st) (ctx-head ctx (car cs)) (list t))))
																	(coe (cdr cs) t (with-st s st)))))))))))
								((null? as)
									(lets ((m s (new-meta s (binder-sort (car bs)) #f)))
										(loop (cdr bs) '() (+ i 1) (cons m out)
											(add-call s (λ () (msg "argument " (binder-name (car bs)) " of " (car pre))) (list m)))))
								(else
									(let ((r (elab-term (car as) (binder-sort (car bs)) (eq? (binder-kind (car bs)) 'bound) (append path (list i)) s)))
										(if (result-ok? r)
											(loop (cdr bs) (cdr as) (+ i 1) (cons (result-value r) out) (result-state r))
											r)))))))
				((pair? pre) (fail-at s 'unknown (msg "unknown term " (car pre)) (append path (list 0))))
				(else (fail-at s 'syntax (msg "not a term: " pre) path))))

		# --Refine

		# the failure at path of expected and actual to unify, saying where they part
		(define (unify-error s kind expected actual path)
			(lets ((ee s (term-sexp s expected))
					(ea s (term-sexp s actual))
					(loc (and (not (eq? kind 'fuel)) (locate-clash (state-get s 'ctx) ee ea)))
					(shown-e (elide 'expected ee))
					(shown-a (elide 'actual ea))
					(clash (and loc
							(list
								(list (math s (elide 'clash (cadr loc))) (caddr loc))
								(list (math s (elide 'clash (cadddr loc))) (car (cddddr loc))))))
					(message
						(case kind
							((unify) "the statements do not unify")
							((occurs) "a metavariable would contain itself")
							(else (msg "out of fuel after " (steps s) " unification steps")))))
				(fail-at s kind message path
					'expected (math s shown-e) 'actual (math s shown-a) 'metas (meta-notes s (shown-metas s (list shown-e shown-a)))
					'clash clash 'expected-term ee 'actual-term ea)))

		# expected and actual unify, or a failure at path
		(define (unify-at s expected actual path)
			(lets ((S (state-get s 'S)) (r st ((store-unify S) (state-get s 'st) expected actual)) (s (with-st s st))
					(kind (and (pair? r) (case (car r) ((clash) 'unify) ((occurs) 'occurs) (else 'fuel)))))
				(cond
					((not kind) (ok #t s))
					((silent? s) (fail-at s kind "" path))
					(else (unify-error s kind expected actual path)))))

		# a goal inside the goal refine works on, in its scope
		(define (new-goal s tgt name path hole)
			(lets ((id (state-get s 'next)) (g s (add-goal s id name tgt path hole (state-get s 'scope))))
				(ok (list 'goal id) (pipe s (put 'next (+ id 1)) (put 'pending (cons g (state-get s 'pending)))))))

		# path of the argument at position i, which is the path itself in a generated term
		(define (child path virtual i) (if virtual path (append path (list i))))

		(define (node? x) (and (pair? x) (memq (car x) '(goal hyp app conv))))

		# ((POSITION . PRE) ...)
		(define (args-at xs i)
			(if (null? xs) '() (cons (cons i (car xs)) (args-at (cdr xs) (+ i 1)))))

		# a node of type ty as a proof of tgt
		(define (coerce s tgt ty node path)
			(let ((r (unify-at s tgt ty path)))
				(if (result-ok? r) (ok (list 'conv tgt ty node) (result-state r)) r)))

		(define (instances S st templates terms)
			(if (null? templates)
				(values '() st)
				(lets ((x st ((store-instance S) st (car templates) terms))
						(xs st (instances S st (cdr templates) terms)))
					(values (cons x xs) st))))

		(define (metas-made s) (caddr ((store-stats (state-get s 'S)) (state-get s 'st))))

		# pre against tgt at path: ok with a proof node. virtual: pre was made by
		# refine-extra-args, so its parts have no place in the source but where (:at PATH P) says; made
		# when a tactic of a proof form made it, and then no part of it has
		(define (elab-proof pre tgt path virtual s)
			(define (inner virtual) (and (eq? virtual 'made) virtual))
			# a part used again (eq?) at the same target is its node again, unless it left goals or made
			# metavariables still unbound: each use needs its own of those, as with-dummies counts them.
			# 'shared maps each part to its (target . node)s by resolved target, as unification only binds
			# more
			# 'unbound is (FLOOR SCANNED . IS): of the metavariables FLOOR up to SCANNED, IS those unbound
			# when last looked at, the latest first. A bound one stays bound, so a look goes on from
			# SCANNED and drops the ones bound since: (values bound? s)
			(define (bound-since s from)
				(lets ((S (state-get s 'S)) (st (state-get s 'st)) (mterms (or (state-get s 'mterms) empty))
						(to (metas-made s))
						(c (state-get s 'unbound))
						(c (if (and c (<= (car c) from) (<= (cadr c) to)) c (list from from))))
					(define (unbound? i)
						(let ((m (get mterms i #f)))
							(or (not m) (lets ((kind x ts ((store-view S) st ((store-deref S) st m)))) (eq? kind 'meta)))))
					(lets ((is (let loop ((i (cadr c)) (is (cddr c))) (if (>= i to) is (loop (+ i 1) (if (unbound? i) (cons i is) is)))))
							(is (let loop ((is is)) (if (and (pair? is) (>= (car is) from) (not (unbound? (car is)))) (loop (cdr is)) is))))
						(values (not (and (pair? is) (>= (car is) from))) (state-put s 'unbound (cons (car c) (cons to is)))))))
			(define (proof pre tgt path virtual s)
				(if (pair? pre)
					(lets ((S (state-get s 'S))
							(t st ((store-resolve S) (state-get s 'st) tgt))
							(s (with-st s st))
							(memo (or (state-get s 'shared) empty))
							(seen (assq t (get memo pre '()))))
						(if seen
							(ok (cdr seen) s)
							(let* ((m0 (metas-made s)) (r (proof-of pre tgt path virtual s)))
								(if (and (result-ok? r) (eq? (state-get (result-state r) 'pending) (state-get s 'pending)))
									(lets ((bound s (bound-since (result-state r) m0)))
										(if bound
											(lets ((t st ((store-resolve S) (state-get s 'st) tgt))
													(memo (or (state-get s 'shared) empty)))
												(ok (result-value r) (state-put (with-st s st) 'shared (put memo pre (cons (cons t (result-value r)) (get memo pre '()))))))
											(ok (result-value r) s)))
									r))))
					(proof-of pre tgt path virtual s)))
			(define (proof-of pre tgt path virtual s)
				(cond
					((and (pair? pre) (eq? (car pre) ':at)) (proof (caddr pre) tgt (cadr pre) (inner virtual) s))
					((and (pair? pre) (eq? (car pre) ':verb)) (coerce s tgt (caddr pre) (cadr pre) path))
					((eq? pre '_) (new-goal s tgt #f path #t))
					((or (eq? pre '?) (meta-symbol? pre)) (new-goal s tgt pre path #t))
					((symbol? pre) (elab-app pre '() 'regular tgt path virtual path s))
					((and (procedure? pre) (not (memv (arity pre) '(2 #f))))
						(fail-at s 'tactic
							(if (eqv? (arity pre) 1)
								"a tactic, as named or with-dummies gives, stands around a whole refine term, not in one: use (by TACTIC) there"
								(msg "a procedure of " (arity pre) " arguments in a refine term: use (by TACTIC)"))
							path))
					((procedure? pre)
						(let ((r (pre tgt s)))
							(if (and (result? r) (or (not (result-ok? r)) (node? (result-value r))))
								r
								(fail-at s 'tactic "a procedure in a refine term gave no proof node: use (by TACTIC)" path))))
					((and (pair? pre) (memq (car pre) '(! !!)) (pair? (cdr pre)) (symbol? (cadr pre)))
						(elab-app (cadr pre) (args-at (cddr pre) 2) (if (eq? (car pre) '!) 'explicit 'bound) tgt path virtual
							(child path virtual 1) s))
					((and (pair? pre) (eq? (car pre) 'by) (state-get s 'by)) => (λ (prove) (prove pre tgt path s)))
					((and (pair? pre) (symbol? (car pre)))
						(elab-app (car pre) (args-at (cdr pre) 1) 'regular tgt path virtual (child path virtual 0) s))
					(else (fail-at s 'syntax (msg "not a proof term: " pre) path))))
			(define (elab-app head args mode tgt path virtual hpath s)
			(let ((h (assq head (state-get s 'hyps))) (t (ctx-thm (state-get s 'ctx) head)))
				(cond
					(h
						(cond
							((not (eq? mode 'regular)) (fail-at s 'syntax (msg "! or !! before hypothesis " head) hpath))
							((assq head (cdr (state-get s 'scope))) (fail-at s 'unknown (msg "have " head "'s proof uses " head) hpath))
							((null? args) (coerce s tgt (cdr h) (list 'hyp head) path))
							(else (extra-args s (list 'hyp head) (cdr h) args tgt path virtual))))
					(t (elab-thm head t args mode tgt path virtual s))
					(else
						(fail-at s 'unknown
							(msg "unknown theorem or hypothesis " head
								(if (get (state-get s 'vars) head #f)
									", which is a variable: arguments that are terms are those of (! THEOREM ARG ...), or (!! THEOREM ARG ...) for the bound ones"
									""))
							hpath)))))
			# after ! or !! before head: the first of args, more than its hypotheses, that is no proof, as a
			# failure, or #false
			(define (too-many head t args mode path virtual s)
				(define (proof? x)
					(or (not (symbol? x)) (memq x '(_ ?)) (meta-symbol? x) (assq x (state-get s 'hyps)) (ctx-thm (state-get s 'ctx) x)))
				(let ((bad (find (λ (a) (not (proof? (cdr a)))) args))
						(names (map binder-name (filter (λ (b) (or (eq? mode 'explicit) (eq? (binder-kind b) 'bound))) (thm-args t))))
						(what (if (eq? mode 'explicit) "term argument" "bound argument")))
					(and bad
						(fail-at s 'arity
							(msg "too many " what "s: " head " has "
								(if (null? names) "none" (msg (length names) ", " (elide 'names names)))
								", and " (cdr bad) ", after them, is no proof")
							(child path virtual (car bad))))))
			(define (elab-thm head t args mode tgt path virtual s)
			(define S (state-get s 'S))
			(let binders ((bs (thm-args t)) (args args) (terms '()) (s s))
				(if (pair? bs)
					(let ((b (car bs)))
						(if (and (pair? args) (or (eq? mode 'explicit) (and (eq? mode 'bound) (eq? (binder-kind b) 'bound))))
							(let ((r (elab-term (cdar args) (binder-sort b) (eq? (binder-kind b) 'bound) (child path virtual (caar args)) s)))
								(if (result-ok? r) (binders (cdr bs) (cdr args) (cons (result-value r) terms) (result-state r)) r))
							(lets ((m s (new-meta s (binder-sort b) #f)))
								(binders (cdr bs) args (cons m terms) s))))
					(lets ((terms (reverse terms))
							(hyps st (instances S (state-get s 'st) (thm-hyp-templates t) terms))
							(concl st ((store-instance S) st (thm-concl-template t) terms))
							(s (add-call (with-st s st) head terms))
							(extra (> (length args) (length hyps)))
							(r (if extra (ok #t s) (unify-at s tgt concl path))))
						# a failure of more arguments than hypotheses, after ! or !!, may be for one that is no proof
						(define (meant r)
							(if (or (result-ok? r) (not extra) (eq? mode 'regular)) r (or (too-many head t args mode path virtual (result-state r)) r)))
						(if (not (result-ok? r))
							r
							(let loop ((hs hyps) (args args) (proofs '()) (s (result-state r)))
								(cond
									((pair? hs)
										(let ((r (if (pair? args)
													(proof (cdar args) (car hs) (child path virtual (caar args)) (inner virtual) s)
													(new-goal s (car hs) #f path #f))))
											(if (result-ok? r)
												(loop (cdr hs) (if (pair? args) (cdr args) args) (cons (result-value r) proofs) (result-state r))
												(meant r))))
									(else
										(let ((node (list 'app head terms (reverse proofs) path)))
											(if extra
												(meant (extra-args s node concl args tgt path virtual))
												(ok (list 'conv tgt concl node) s)))))))))))
			# node of type ty applied to more arguments than it has hypotheses: refine-extra-args
			# makes a new term from (:verb NODE TY) and the arguments, each as (:at PATH PRE)
			(define (extra-args s node ty args tgt path virtual)
				(let ((hook (state-get s 'extra)))
					(if (not hook)
						(fail-at s 'arity "more arguments than hypotheses, and no refine-extra-args" (child path virtual (caar args)))
						(let ((pre (hook (list ':verb node ty) (map (λ (a) (list ':at (child path virtual (car a)) (cdr a))) args))))
							((traced (list 'refine-extra-args (cadr node) (map cdr args)) (λ (s) (proof pre tgt path (or (inner virtual) #t) s))) s)))))
			(lets ((m (metas-made s)) (r (proof pre tgt path virtual (state-put s 'unbound (list m m)))))
				(make-result (result-ok? r) (result-value r) (state-put (result-state r) 'unbound (state-get s 'unbound)))))

		# MM1's (f x @ g y) is (f x (g y)); transpiled proofs keep the @ their source wrote. A list with
		# head data stays as it is. A part used again (eq?) is desugared once, and a part with no @ is
		# itself, so refine sees the sharing
		(define (at-desugar pre data)
			(define (walk pre memo)
				(cond
					((or (not (and (pair? pre) (list? pre))) (and data (eq? (car pre) data))) (values pre memo))
					((get memo pre #f) => (λ (x) (values x memo)))
					(else
						(let loop ((xs pre) (out '()) (memo memo))
							(cond
								((null? xs)
									(let* ((ys (reverse out))
											(x (if (let same ((a pre) (b ys)) (or (null? a) (and (eq? (car a) (car b)) (same (cdr a) (cdr b))))) pre ys)))
										(values x (put memo pre x))))
								((and (eq? (car xs) '@) (pair? (cdr xs)))
									(lets ((x memo (walk (cdr xs) memo)) (x (append (reverse out) (list x))))
										(values x (put memo pre x))))
								(else (lets ((x memo (walk (car xs) memo))) (loop (cdr xs) (cons x out) memo))))))))
			(lets ((x memo (walk pre empty))) x))

		# refine pre against the first goal; the goals it leaves come first
		(define (refine-term pre)
			(traced (list 'refine (elide 'term pre))
				(λ (s)
					(let ((goals (state-get s 'goals)))
						(if (null? goals)
							(fail-at s 'tactic "refine: no goals" #f)
							(lets ((g (car goals))
									(s0 s)
									(s (pipe s (put 'goals (cdr goals)) (put 'pending '()) (put 'proof pre) (put 'shared #f) (put 'goal (goal-target g))
										(put 'scope (goal-scope s (goal-id g)))))
									(r (elab-proof pre (goal-target g) '() #f s)))
								(if (result-ok? r)
									(let ((s (result-state r)))
										(ok #t
											(pipe s
												(put 'assigned (put (state-get s 'assigned) (goal-id g) (result-value r)))
												(put 'goals (append (reverse (state-get s 'pending)) (cdr goals)))
												(put 'pending '())
												(put 'proof (state-get s0 'proof))
												(put 'shared (state-get s0 'shared))
												(put 'goal (state-get s0 'goal))
												(put 'scope (state-get s0 'scope)))))
									r)))))))

		(define (refine pre) (refine-term (at-desugar pre #f)))

		# a procedure for a refine term: m proves the part's target as its first goal, and the goals m
		# leaves join the goals of the refine
		(define (by m)
			(λ (tgt s)
				(lets ((id (state-get s 'next))
						(goals (state-get s 'goals))
						(scope (state-get s 'scope))
						(g s (add-goal s id #f tgt '() #f (cons (car scope) (cons (cons #f id) (cdr scope)))))
						(r (m (pipe s (put 'next (+ id 1)) (put 'goals (list g))))))
					(if (result-ok? r)
						(let ((s2 (result-state r)))
							(ok (list 'goal id)
								(pipe s2
									(put 'pending (append (reverse (state-get s2 'goals)) (state-get s2 'pending)))
									(put 'goals goals))))
						r))))

		# prove store term t with m on it as the only goal, in the scope of the first goal, then go on
		# with it as hypothesis name. The goals inside no have's proof may use name, those inside one
		# may not: so no proof reaches itself through haves (elab-app rejects only a have's own name)
		(define (have-term name t m)
			(λ (s)
				(lets ((id (state-get s 'next))
						(goals (state-get s 'goals))
						(scope (if (pair? goals) (goal-scope s (goal-id (car goals))) (cons (map car (state-get s 'hyps)) '())))
						(g s (add-goal s id name t '() #f (cons (car scope) (cons (cons name id) (cdr scope)))))
						(r2 (m (pipe s (put 'next (+ id 1)) (put 'goals (list g))))))
					(if (not (result-ok? r2))
						r2
						(let ((s2 (result-state r2)))
							(ok #t
								(pipe s2
									(put 'goals (append (state-get s2 'goals) goals))
									(put 'info (ff-map (λ (i x) (if (any car (caddr x)) x (list (car x) (append (cadr x) (list name)) (caddr x)))) (state-get s2 'info)))
									(put 'hyps (append (state-get s2 'hyps) (list (cons name t))))
									(put 'haves (put (state-get s2 'haves) name id)))))))))

		# prove stmt, a math string, with m on it as the only goal, then go on with it as hypothesis name
		(define (have name stmt m)
			(traced (list 'have name stmt)
				(λ (s)
					(let ((r (parse-formula s stmt #f)))
						(cond
							((string? r) (fail-at s 'syntax r #f))
							((string? (cdr r)) (fail-at s (car r) (cdr r) #f))
							(else (lets ((s (formula-dummies s (caddr r)))
									(vars (ff-fold (λ (ff name bt) (put ff name (cdr bt))) empty (state-get s 'vars)))
									(t st (build (state-get s 'S) (state-get s 'st) (state-get s 'ctx) (car r) vars)))
								((have-term name t m) (with-st s st)))))))))

		# --The proof

		(define (node-path node)
			(case (car node)
				((app) (list-ref node 4))
				((conv) (node-path (cadddr node)))
				(else '())))

		(define (fold-terms f xs s)
			(if (null? xs)
				(values '() s)
				(lets ((y s (f (car xs) s)) (ys s (fold-terms f (cdr xs) s)))
					(values (cons y ys) s))))

		# the bound variables and dummies of the declaration
		(define (bound-count s)
			(ff-fold (λ (n name bt) (if (eq? (binder-kind (car bt)) 'bound) (+ n 1) n)) 0 (state-get s 'vars)))

		(define (ff-any? p ff) (ff-fold (λ (acc k v) (or acc (p k v))) #f ff))

		(define (mentions? e x) (if (pair? e) (any (λ (y) (mentions? y x)) e) (eq? e x)))

		(define (has-meta? e)
			(if (pair? e) (any has-meta? (cdr e)) (meta-symbol? e)))

		# has-meta? of e, free an ff of the lists known to have none, which shared parts are found in
		# again: (values HAS FREE)
		(define (meta-in e free)
			(cond
				((not (pair? e)) (values (meta-symbol? e) free))
				((get free e #f) (values #f free))
				(else
					(let loop ((xs (cdr e)) (free free))
						(if (null? xs)
							(values #f (put free e #t))
							(lets ((m free (meta-in (car xs) free))) (if m (values #t free) (loop (cdr xs) free))))))))

		# the variables of the declaration as MM0 binders, dummies as .x: SORT
		(define (var-texts s)
			(define (sym x) (symbol->string x))
			(define (words xs) (fold (λ (acc x) (string-append acc " " (sym x))) "" xs))
			(map
				(λ (name)
					(let ((b (car (get (state-get s 'vars) name #f))))
						(cond
							((member (list name (binder-sort b)) (state-get s 'dummies)) (string-append "." (sym name) ": " (sym (binder-sort b))))
							((eq? (binder-kind b) 'bound) (string-append "{" (sym name) ": " (sym (binder-sort b)) "}"))
							(else (string-append "(" (sym name) ": " (sym (binder-sort b)) (words (binder-deps b)) ")")))))
				(state-get s 'names)))

		# the open goals: those of goals, then those the proof reaches that are not there (MM1's
		# set-goals may drop one), as ids in order
		(define (open-goals s)
			(define assigned (state-get s 'assigned))
			# seen: goal ids and, as refine shares them, app and conv nodes
			(define (visit node seen out)
				(case (car node)
					((app conv)
						(if (get seen node #f) (values seen out) (visit-parts node (put seen node #t) out)))
					(else (visit-parts node seen out))))
			(define (visit-parts node seen out)
				(case (car node)
					((goal)
						(let ((id (cadr node)))
							(cond
								((get seen id #f) (values seen out))
								((get assigned id #f) => (λ (p) (visit p (put seen id #t) out)))
								(else (values (put seen id #t) (cons id out))))))
					((hyp)
						(let ((id (get (state-get s 'haves) (cadr node) #f)))
							(if id (visit (list 'goal id) seen out) (values seen out))))
					((app)
						(let loop ((ps (cadddr node)) (seen seen) (out out))
							(if (null? ps)
								(values seen out)
								(lets ((seen out (visit (car ps) seen out))) (loop (cdr ps) seen out)))))
					((conv) (visit (cadddr node) seen out))
					(else (values seen out))))
			(lets ((listed (filter (λ (id) (not (get assigned id #f))) (map goal-id (state-get s 'goals))))
					(seen out (visit (list 'goal 0) empty '())))
				(append listed (filter (λ (id) (not (memv id listed))) (reverse out)))))

		# term t resolved, as an S-expression whose unnamed metavariables are ?_1, ?_2, ... in the order
		# they first occur, after those numbered in metas: (values e metas s)
		(define (renumber s t metas)
			(define S (state-get s 'S))
			(define (walk e ff)
				(cond
					((and (pair? e) (eq? (car e) ':meta))
						(let ((k (or (get ff (cadr e) #f) (+ 1 (ff-fold (λ (n k v) (+ n 1)) 0 ff)))))
							(values (string->symbol (string-append "?_" (number->string k 10))) (put ff (cadr e) k))))
					((pair? e)
						(lets ((x ff (walk (car e) ff)) (xs ff (walk (cdr e) ff)))
							(values (cons x xs) ff)))
					(else (values e ff))))
			(lets ((r st ((store-resolve S) (state-get s 'st) t))
					(e metas
						(walk
							(unbuild S st (state-get s 'ctx) r (state-get s 'names)
								(λ (i) (or (get (state-get s 'mnames) i #f) (list ':meta i))))
							metas)))
				(values e metas (with-st s st))))

		# goals ids left: every one a record (hole (name N) (path P) (type T) (hyps H)), N its name,
		# _ or goal when the proof term has no hole there, H the hypotheses it may use
		(define (goals-error s ids)
			(let loop ((left ids) (holes '()) (metas empty) (types '()) (s s))
				(if (pair? left)
					(lets ((x (get (state-get s 'info) (car left) #f)) (g (car x))
							(e metas s (renumber s (goal-target g) metas)))
						(loop (cdr left)
							(cons
								(list 'hole (list 'name (or (goal-name g) (if (goal-hole? g) '_ 'goal))) (list 'path (step-path s (goal-path g)))
									(list 'type (math s (elide 'type e))) (list 'hyps (cadr x)))
								holes)
							metas (cons e types) s))
					(lets ((holes (reverse holes)) (n (length holes)))
						(fail-at s 'goals (msg n " goal" (if (= n 1) "" "s") " left") (goal-path (car (get (state-get s 'info) (car ids) #f)))
							'holes holes 'types (reverse types) 'metas (meta-notes s (renumbered metas)) 'vars (let ((vs (var-texts s))) (and (pair? vs) vs)))))))

		# the proof of the declaration from the root goal, with its conversions: ok with the proof as
		# an S-expression, or fail when goals or metavariables are left, or a have's proof uses it
		(define (extract s)
			(let ((open (open-goals s)))
				(if (pair? open)
					(goals-error s open)
					(call/cc
						(λ (k)
							(define ctx (state-get s 'ctx))
							# the binders by name as they are in s: extract adds dummies as it goes, which
							# later disjointness checks must see
							(define (vars-of s)
								(let ((vs (state-get s 'vars)) (memo (state-get s 'extract-vars)))
									(if (and memo (eq? (car memo) vs))
										(values (cdr memo) s)
										(let ((ff (ff-fold (λ (ff name bt) (put ff name (car bt))) empty vs)))
											(values ff (state-put s 'extract-vars (cons vs ff)))))))
							(define (bound-var? vars x)
								(and (symbol? x) (let ((b (get vars x #f))) (and b (eq? (binder-kind b) 'bound)))))
							# t resolved as an S-expression; extract binds no metavariable and only adds
							# names, so 1 memo of unbuild serves the whole proof
							(define (closed s t path)
								(lets ((S (state-get s 'S))
										(r st ((store-resolve S) (state-get s 'st) t))
										(e memo (unbuild-memo S st ctx r (state-get s 'names) (λ (i) (get (state-get s 'mnames) i #f))
												(or (state-get s 'extract-memo) empty)))
										(m free (meta-in e (or (state-get s 'extract-free) empty)))
										(s (pipe (with-st s st) (put 'extract-memo memo) (put 'extract-free free))))
									(if m
										(k (fail-at s 'unsolved (msg "a metavariable has no value: " (math s e)) path 'metas (meta-notes s (shown-metas s (list e)))))
										(values e s))))
							# a node refine shared, or a have's proof used again, is 1 proof again: 'extract-walk maps
							# it to its proof. A walked node reaches no have being walked, whatever within is: a cycle
							# through it fails the first walk, which goes round it once more before the memo has it
							(define (walk node s within)
								(if (memq (car node) '(app conv))
									(let ((p (get (or (state-get s 'extract-walk) empty) node #f)))
										(if p
											(values p s)
											(lets ((p s (walk-node node s within)))
												(values p (state-put s 'extract-walk (put (or (state-get s 'extract-walk) empty) node p))))))
									(walk-node node s within)))
							(define (walk-node node s within)
								(case (car node)
									((goal)
										(let ((p (get (state-get s 'assigned) (cadr node) #f)))
											(if p (walk p s within) (k (goals-error s (list (cadr node)))))))
									# within: the haves whose proofs are being walked
									((hyp)
										(let ((name (cadr node)) (id (get (state-get s 'haves) (cadr node) #f)))
											(cond
												((not id) (values name s))
												((memq name within) (k (fail-at s 'unknown (msg "have " name "'s proof uses " name) #f)))
												(else (walk (list 'goal id) s (cons name within))))))
									((app)
										(lets ((path (list-ref node 4))
												(args s (fold-terms (λ (t s) (closed s t path)) (caddr node) s))
												(binders (thm-args (ctx-thm ctx (cadr node))))
												(vars s (vars-of s))
												(bad (find (λ (bx) (and (eq? (binder-kind (car bx)) 'bound) (not (bound-var? vars (cdr bx))))) (zip cons binders args)))
												(dv (dv-violation ctx vars binders args)))
											(cond
												(bad (k (fail-at s 'sort (msg "bound variable " (binder-name (car bad)) " of " (cadr node) " := " (math s (cdr bad)) ", not a bound variable") path)))
												(dv (k (fail-at s 'dv (msg dv " in " (cadr node)) path))))
											(lets ((ps s (fold-terms (λ (p s) (walk p s within)) (cadddr node) s)))
												(values (cons (cadr node) (cons args ps)) s))))
									(else
										(lets ((path (node-path (cadddr node)))
												(et s (closed s (cadr node) path))
												(ey s (closed s (caddr node) path))
												(p s (walk (cadddr node) s within))
												(r (conversion ctx et ey)))
											(if (eq? r 'fail)
												(k (fail-at s 'replay (if (silent? s) "" (msg "no conversion from " (math s et) " to " (math s ey))) path)))
											# dummies of unfoldings that met no variable become dummies of the declaration;
											# at mm0-c's limit of 55 an earlier one of the sort that the conversion does
											# not mention is used again, as MM1 tactics name them from a pool
											(lets ((c s (let loop ((left (cdr r)) (sub empty) (s s))
															(define (spare sort)
																(and (>= (bound-count s) 55)
																	(find (λ (d) (and (eq? (cadr d) sort) (not (ff-any? (λ (k v) (eq? v (car d))) sub)) (not (mentions? (car r) (car d)))))
																		(state-get s 'dummies))))
															(cond
																((null? left)
																	(values (and (car r) (let rename ((x (car r))) (cond ((symbol? x) (get sub x x)) ((pair? x) (map rename x)) (else x)))) s))
																((spare (cadr (car left))) => (λ (d) (loop (cdr left) (put sub (car (car left)) (car d)) s)))
																(else
																	(lets ((name (fresh-name s)) (t s (new-dummy s name (cadr (car left)))))
																		(loop (cdr left) (put sub (car (car left)) name) s))))))
													(vars s (vars-of s))
													(clash (and c (conv-dummy-clash c (λ (e) (expr-deps ctx vars e))))))
												# the store gave a dummy of an unfolding a variable the arguments use
												(if clash (k (fail-at s 'dv clash path)))
												(values (if c (list ':conv et c p) p) s))))))
							(lets ((p s (walk (list 'goal 0) (state-put s 'extract-walk #f) '()))) (ok p s)))))))))
