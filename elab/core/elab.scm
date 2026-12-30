# Elaboration: the declarations of proof files (core file), units inlined between enter and leave
# items, run in order (run-decls), and the pieces of the output they make (entries-pieces). With what
# it imports this is all that makes a unit's result, so its library's key is in the key of each
# cached result (core cache): what does not change a result goes to (core main)

(define-library (core elab)
	(import (owl toplevel) (ya store)
		(mm0 error) (mm0 lex) (mm0 env) (mm0 parse) (mm0 load)
		(core error) (core context) (core conv) (core tactic) (core steps) (core replay) (core mm1) (core text) (out mmu) (out mmb))
	(export opt decl-error public flat-decls notation-kinds unshare value-item? with-object kept-outcome? run-decls entries-pieces proof-names)
	(begin
		# a run: the options of the command line and what the file sets
		(define (opt run k) (get run k #f))

		# the declaration of MM0 text in env: decl, or a fault
		(define (parse-text env text)
			(lets ((bv (list->bytevector (string->bytes text)))
					(toks atoms (lex bv empty-atoms))
					(r (parse-statement env atoms bv toks)))
				(cond
					((fault? r) r)
					((not (car r)) (make-fault 'syntax 0 #f "no statement"))
					((not (eq? (tok-kind (car (cadr r))) 'eof)) (make-fault 'syntax 0 #f "more than 1 statement"))
					(else (car r)))))

		# the sort of expression e, or a message; vars: name → binder
		(define (expr-sort env vars e)
			(cond
				((symbol? e) (let ((b (get vars e #f))) (if b (binder-sort b) (msg "unknown variable " e))))
				((and (pair? e) (symbol? (car e)) (env-term env (car e)))
					=> (λ (d)
						(let loop ((bs (term-args d)) (as (cdr e)))
							(cond
								((and (null? bs) (null? as)) (car (term-ret d)))
								((or (null? bs) (not (pair? as))) (msg (car e) " takes " (length (term-args d)) " arguments: " e))
								((eq? (binder-kind (car bs)) 'bound)
									(let ((v (and (symbol? (car as)) (get vars (car as) #f))))
										(if (and v (eq? (binder-kind v) 'bound) (eq? (binder-sort v) (binder-sort (car bs))))
											(loop (cdr bs) (cdr as))
											(msg "not a bound variable of sort " (binder-sort (car bs)) ": " (car as)))))
								(else
									(let ((s (expr-sort env vars (car as))))
										(cond
											((string? s) s)
											((eq? s (binder-sort (car bs))) (loop (cdr bs) (cdr as)))
											(else (msg "expected sort " (binder-sort (car bs)) ", found " s ": " (car as))))))))))
				(else (msg "not an expression: " e))))

		# a generated def or theorem, checked as the parser checks a statement: decl or a fault
		(define (check-decl env d)
			(define (bad . parts) (make-fault 'statement #f (and (pair? d) (pair? (cdr d)) (cadr d)) (msg* parts)))
			# name → binder, the empty ff (#false) when there are none, or a fault
			(define (binders-ok bs)
				(let loop ((bs bs) (vars empty))
					(cond
						((null? bs) vars)
						((not (and (list? (car bs)) (= (length (car bs)) 4) (memq (binder-kind (car bs)) '(bound reg))
								(symbol? (binder-name (car bs))) (env-sort env (binder-sort (car bs))) (list? (binder-deps (car bs)))
								(all (λ (x) (let ((v (get vars x #f))) (and v (eq? (binder-kind v) 'bound)))) (binder-deps (car bs)))))
							(bad "not a binder: " (car bs)))
						(else (loop (cdr bs) (put vars (binder-name (car bs)) (car bs)))))))
			(define (bound-count bs) (length (filter (λ (b) (eq? (binder-kind b) 'bound)) bs)))
			# the bound variables free in e, a well-sorted expression; a regular variable has its deps free
			(define (free vars e)
				(cond
					((symbol? e) (let ((b (get vars e #f))) (if (eq? (binder-kind b) 'bound) (list e) (binder-deps b))))
					((pair? e)
						(let* ((t (env-term env (car e))) (bs (term-args t))
								(at (λ (n) (let loop ((bs bs) (as (cdr e))) (if (eq? (binder-name (car bs)) n) (car as) (loop (cdr bs) (cdr as)))))))
							(let loop ((bs bs) (as (cdr e)) (out (map at (cadr (term-ret t)))))
								(cond
									((null? bs) out)
									((eq? (binder-kind (car bs)) 'bound) (loop (cdr bs) (cdr as) out))
									(else
										(let ((inner (map at (binder-deps (car bs)))))
											(loop (cdr bs) (cdr as) (append (filter (λ (v) (not (memq v inner))) (free vars (car as))) out))))))))
					(else '())))
			# the binders with the dummies (NAME SORT) as bound variables, or a fault, as the parser checks them
			(define (dummies-ok vars ds)
				(let loop ((ds ds) (vars vars))
					(cond
						((null? ds) vars)
						((not (and (list? (car ds)) (= (length (car ds)) 2) (symbol? (caar ds)) (env-sort env (cadar ds))))
							(bad "not a dummy: " (car ds)))
						((get vars (caar ds) #f) (bad "a dummy named as another variable: " (caar ds)))
						((any (λ (m) (memq m (env-sort env (cadar ds)))) '(strict free))
							(bad "sort " (cadar ds) " has no dummy variables"))
						(else (loop (cdr ds) (put vars (caar ds) (list 'bound (caar ds) (cadar ds) '())))))))
			(define (provable e vars)
				(let ((s (expr-sort env vars e)))
					(cond
						((string? s) s)
						((memq 'provable (env-sort env s)) #f)
						(else (msg "a statement of sort " s ", which is not provable")))))
			(cond
				((not (and (list? d) (pair? d) (memq (decl-kind d) '(def theorem)) (symbol? (decl-name d)) (list? (caddr d))))
					(bad "not a def or theorem: " d))
				((eq? (decl-kind d) 'def)
					(let* ((args (if (and (= (length d) 6) (list? (list-ref d 4))) (binders-ok (caddr d)) 'bad))
							(vars (if (or (eq? args 'bad) (fault? args)) args (dummies-ok args (list-ref d 4)))))
						(cond
							((eq? vars 'bad) (bad "not a def: " d))
							((fault? vars) vars)
							((and (pair? (list-ref d 4)) (not (list-ref d 5))) (bad "a def without a value has no dummies"))
							((not (and (list? (cadddr d)) (= (length (cadddr d)) 2) (env-sort env (car (cadddr d))) (list? (cadr (cadddr d))))) (bad "not a type: " (cadddr d)))
							((find (λ (v) (not (any (λ (b) (and (eq? (binder-name b) v) (eq? (binder-kind b) 'bound))) (caddr d)))) (cadr (cadddr d)))
								=> (λ (v) (bad "the type depends on " v ", not a bound binder")))
							((> (+ (bound-count (caddr d)) (length (list-ref d 4))) 55)
								(bad "a def with more than 55 bound variables and dummies, mm0-c's limit"))
							((not (list-ref d 5)) d)
							(else
								(let ((s (expr-sort env vars (list-ref d 5))))
									(cond
										((string? s) (bad s))
										((not (eq? s (car (cadddr d)))) (bad "the value has sort " s ", not " (car (cadddr d))))
										((filter (λ (v) (not (memq v (cadr (cadddr d))))) (free vars (list-ref d 5)))
											=> (λ (vs) (if (null? vs) d (bad "the value depends on " (car vs) ", not on the type's variables"))))
										(else d)))))))
				(else
					(let ((vars (if (= (length d) 5) (binders-ok (caddr d)) 'bad)))
						(cond
							((eq? vars 'bad) (bad "not a theorem: " d))
							((fault? vars) vars)
							((not (and (list? (cadddr d)) (all (λ (h) (and (list? h) (= (length h) 2) (symbol? (car h)))) (cadddr d))))
								(bad "not a hypothesis list: " (cadddr d)))
							((> (bound-count (caddr d)) 55) (bad "a theorem with more than 55 bound variables, mm0-c's limit"))
							(else
								(let ((m (any (λ (e) (provable e vars)) (append (map cadr (cadddr d)) (list (list-ref d 4))))))
									(if m (bad m) d))))))))

		# a generator's result as declaration items, or a message
		(define (generated r)
			(define (decl? x)
				(and (list? x) (= (length x) 3) (pair? (cadr x)) (memq (car (cadr x)) '(def theorem)) (pair? (cdr (cadr x)))))
			(define (item x)
				(list (car (cadr x)) (cadr (cadr x)) (car x) (cadr x) (if (eq? (car (cadr x)) 'theorem) (cons (caddr x) '()) #f)))
			(if (string? r) r
				(let loop ((xs r) (out '()))
					(cond
						((null? xs) (reverse out))
						# the rest of a list given in pieces, made when the items before it are done
						((function? xs) (reverse (cons (list 'generate #f 'pub "" (λ (env param) (xs))) out)))
						((and (pair? xs) (decl? (car xs))) (loop (cdr xs) (cons (item (car xs)) out)))
						(else (msg "a generator returns ((VIS DECL PROOF) ...), not " (elide 'term r)))))))

		(define (decl-error run kind name message . fields)
			(let ((unit (and (symbol? name) (get (opt run 'origin) name #f))))
				(make-error* kind message
					(append (list 'file (or unit (opt run 'file)) 'line (and (not unit) (get (opt run 'lines) name #f)) 'decl name) fields))))

		# (:proof DUMMIES PROOF) when the replay checker accepts proof, else an error
		(define (checked run ctx d dummies proof)
			(let ((check (replay ctx (list-ref d 2) (list-ref d 3) (list-ref d 4) dummies proof)))
				(if (eq? check #t)
					(list ':proof dummies proof)
					(decl-error run 'replay (decl-name d) (string-append "the checker rejects the proof: " check)))))

		# unification steps per declaration: R3.1.1's fera_rCallFit, a whole block run, takes 1.15M
		(define default-fuel 4000000)

		# the outcome of elaborating 1 theorem: (values proof-or-error steps st world), world the Lisp
		# world its proof changed, else #false; --fuel over the options in scope
		# The option watch, of (fix main) only and never in a job, is a procedure STATE OUTCOME → what is
		# the outcome of a proof form instead, STATE that of (core steps) at its end
		(define (elaborate run S st ctx d proof)
			(lets ((name (decl-name d)) (args (list-ref d 2)) (hyps (list-ref d 3)) (concl (list-ref d 4))
					(mark st ((store-checkpoint S) st))
					(options (ctx-get ctx 'options))
					(fuel (or (opt run 'fuel) (get options 'fuel #f) default-fuel))
					(st ((store-set-fuel S) st fuel))
					(unit (ctx-get ctx 'unit))
					(extra (and (not (opt run 'no-extra-args)) (get options 'extra-args #f)))
					(world (ctx-get ctx 'world))
					(s (mm1-enter (start-state S st ctx name (or unit (opt run 'file)) (and (not unit) (get (opt run 'lines) name #f)) args hyps concl extra) world))
					(s (state-put s 'silent (opt run 'silent)))
					(steps0 (state-get s 'steps0))
					(steps? (and (pair? proof) (eq? (car proof) ':steps)))
					(tac
						(cond
							(steps? (prove-steps (cdr proof) (ctx-get ctx 'tactics) d fuel))
							((procedure? proof) proof)
							(else (refine proof))))
					(r ((traced (list 'theorem name) tac) s))
					(world dirty (mm1-leave (result-state r) world))
					# the steps are extracted and replay-checked one by one
					(r (if (and (result-ok? r) (not steps?)) (extract (result-state r)) r))
					(st (state-get (result-state r) 'st))
					(steps (- (car ((store-stats S) st)) steps0))
					(st ((store-rollback S) st mark))
					(watched (λ (out) (if (and steps? (opt run 'watch)) ((opt run 'watch) (result-state r) out) out))))
				(if (not (result-ok? r))
					(values (watched (result-value r)) steps st #f)
					(let ((dummies (state-get (result-state r) 'dummies)))
						(values (if steps? (watched (list ':proof dummies (result-value r))) (checked run ctx d dummies (result-value r))) steps st (and dirty world))))))

		# what is no MMU proof in DUMMIES PROOF, as (PART), or #false. Its form only: names are symbols,
		# lists are proper, and a subproof has the parts its head says
		(define (malformed dummies proof)
			(define (names? x) (or (symbol? x) (and (list? x) (all names? x))))
			(define (walk p)
				(define (parts ok? subproofs)
					(if ok? (fold (λ (bad q) (or bad (walk q))) #f subproofs) (list p)))
				(cond
					((symbol? p) #f)
					((not (and (list? p) (> (length p) 1) (symbol? (car p)))) (list p))
					((eq? (car p) ':conv)
						(parts (and (= (length p) 4) (names? (cadr p)) (names? (caddr p))) (drop p 3)))
					((eq? (car p) ':let)
						(parts (and (= (length p) 4) (symbol? (cadr p))) (drop p 2)))
					(else (parts (and (list? (cadr p)) (names? (cadr p))) (drop p 2)))))
			(if (and (list? dummies) (all (λ (x) (and (list? x) (= (length x) 2) (all symbol? x))) dummies))
				(walk proof)
				(list dummies)))

		# p with MMU's (:let H P BODY) sharing expanded
		(define (unshare p)
			(let walk ((p p) (lets empty))
				(cond
					((symbol? p) (get lets p p))
					((not (pair? p)) p)
					((eq? (car p) ':let) (walk (cadddr p) (put lets (cadr p) (walk (caddr p) lets))))
					((eq? (car p) ':conv) (list ':conv (cadr p) (caddr p) (walk (cadddr p) lets)))
					(else (cons (car p) (cons (cadr p) (map (λ (q) (walk q lets)) (cddr p))))))))

		# a theorem's proof: a refine term, a tactic or (:steps STEP ... LAST), the proof form (core
		# steps), is elaborated; (:exact DUMMIES PROOF), the
		# explicit term mm0-rs found, is replay-checked only; (:frozen DUMMIES PROOF) is MMU taken as
		# it is, not replay-checked, for what reads the output to judge, the MMB writer, mm0-rs and
		# mm0-c (ELABORATOR.md E12.6, E12.8): (values outcome steps st world), as elaborate
		(define (prove run S st ctx d proof)
			(cond
				((and (pair? proof) (memq (car proof) '(:exact :frozen)) (= (length proof) 3) (malformed (cadr proof) (caddr proof)))
					=> (λ (bad) (values (decl-error run 'syntax (decl-name d) (msg "not an MMU proof: " (car bad))) 0 st #f)))
				((and (pair? proof) (eq? (car proof) ':exact) (= (length proof) 3))
					(values (checked run ctx d (cadr proof) (unshare (caddr proof))) 0 st #f))
				((and (pair? proof) (eq? (car proof) ':frozen) (= (length proof) 3))
					(values (list ':proof (cadr proof) (caddr proof)) 0 st #f))
				(else (elaborate run S st ctx d proof))))

		# templates of an axiom or theorem: (values info st)
		(define (thm-info S st ctx d)
			(lets ((args (list-ref d 2)) (hyps (list-ref d 3)) (concl (list-ref d 4))
					(vars st (binder-vars S st args (store-formal S)))
					(hts st (build-list S st ctx (map cadr hyps) vars))
					(ct st (build S st ctx concl vars)))
				(values (list args hyps concl hts ct) st)))

		# the public form of a declaration, as the .mm0 has it, or #false
		(define (public d vis)
			(cond
				((eq? vis 'local) #f)
				((and (eq? (decl-kind d) 'def) (eq? vis 'abstract)) (append (take d 5) (list #f)))
				(else d)))

		# the declarations of a loaded .mm0 and of its imports, each file once, in the order mm0-rs join
		# puts them; files are named by their cache keys
		(define (flat-decls loaded cache)
			(foldr append '()
				(map (λ (f) (filter (λ (d) (not (eq? (decl-kind d) 'import))) (cdr (get cache f #f))))
					(env-files (car loaded)))))

		(define notation-kinds '(delimiter prefix infixl infixr coercion notation))

		# the items of the frozen MMU file at path and the notations of its .mm0, if any:
		# (ITEMS (FILE . NOTATIONS) ...) per .mm0 file of its closure, or an error
		(define (read-frozen run path mm0)
			(lets ((fs (opt run 'fs))
					(at (λ (p) (normalize-path (string-append (opt run 'base) "/" p))))
					(name (string->symbol path))
					(bv (read-file-chunks fs (at path)))
					(items atoms (if bv (mmu-read-chunks bv empty-atoms) (values #f empty-atoms))))
				(cond
					((not bv) (decl-error run 'io name (msg "cannot read " (at path))))
					((string? items) (decl-error run 'syntax name (msg (at path) ": " items)))
					((not mm0) (cons items '()))
					(else
						(lets ((loaded cache atoms (load-file fs empty-cache atoms (at mm0))))
							(cond
								((mm0-error? loaded) (decl-error run 'io name (format-error loaded)))
								((not (pair? loaded)) (decl-error run 'io name (msg "cannot read " (at mm0))))
								(else
									(let* ((decls (flat-decls loaded cache)) (problem (items-against-mm0 items decls)))
										(if problem
											(decl-error run 'statement name (msg (at path) ": " problem))
											(cons items
												(map (λ (f) (cons f (filter (λ (d) (memq (decl-kind d) notation-kinds)) (cdr (get cache f #f)))))
													(env-files (car loaded)))))))))))))

		# def d, which the environment in scope has, added to ctx with its head: (values ctx st). Its
		# value, if it has one and is not sealed, is the head's body in the store, the dummies formals
		# after the arguments, so each unfolding gets fresh metavariables for them; it ranks as in scope
		(define (add-def S ctx st d sealed)
			(lets ((name (decl-name d)) (args (list-ref d 2)) (dummies (list-ref d 4)) (value (list-ref d 5))
					(ctx (ctx-add-head ctx name)))
				(define (defined st) (values (ctx-add-def ctx name (list args value dummies)) ((store-rank S) st (ctx-head ctx name) (ctx-rank ctx name))))
				(cond
					((or (not value) sealed) (values (ctx-add-def ctx name (list args #f dummies)) st))
					((eq? value #true) (defined ((store-close S) st (ctx-head ctx name))))
					(else
						(lets ((vars st (binder-vars S st (append args (map (λ (x) (list 'bound (car x) (cadr x) '())) dummies)) (store-formal S)))
								(body st (build S st ctx value vars)))
							(defined ((store-define S) st (ctx-head ctx name) body)))))))

		# --Scopes. A unit is elaborated against the declarations of its imports' closure only, as
		# MM1 elaborates a file against the environments it imports, merged in import order. ctx keeps
		# the scope of the unit being elaborated:
		#   env      its environment
		#   unit     its name, #false for the proof file; unit-key its cache entry
		#   steps    what it added to env itself, newest first: declarations, (file PATH NOTATION ...) of a
		#            frozen .mm0 with its notations
		#   order    the units env has, newest first; in an ff of unit → #true
		#   fresh    whether env is still empty
		#   ranked   whether the store's ranks are env's
		#   stack    the scopes of the units that import it, innermost first
		#   exports  unit → (ENV . ORDER) when it ends, ORDER oldest first and itself last
		#   own      unit → its steps, oldest first
		#   options  set-option's options in scope: the unit's own over its imports', a later import's
		#            over an earlier one's, as MM1 merges globals; unit-options unit → its options at its end
		#   tactics  the tactics in scope for (by NAME ...), name → (UNIT . PROCEDURE), each name 1 unit's;
		#            unit-tactics unit → its tactics at its end
		#   world    the Lisp world of (core mm1), each import's over it (mm1-world-merge); unit-worlds
		#            unit → its world at its end
		#   dirty    whether the unit changed its world: its MM1 Lisp ran effects that later units may
		#            see, so the result cache cannot stand for it and gets no entry of it
		(define scope-fields '(env unit unit-key steps order in fresh options tactics world dirty))

		(define (scope-start ctx unit key)
			(pipe ctx (ctx-put 'env env-empty) (ctx-put 'unit unit) (ctx-put 'unit-key key) (ctx-put 'steps '()) (ctx-put 'options empty)
				(ctx-put 'tactics empty)
				(ctx-put 'world mm1-world-empty) (ctx-put 'dirty #f)
				(ctx-put 'order '()) (ctx-put 'in empty) (ctx-put 'fresh #t) (ctx-put 'ranked #f)))

		(define (env-step env x)
			(if (eq? (car x) 'file)
				(let ((env (fold (λ (env d) (if (fault? env) env (env-add env d))) env (cddr x))))
					(if (fault? env) env (env-add-file env (cadr x))))
				(env-add env x)))

		(define (in-scope? env d)
			(case (decl-kind d)
				((term def) (env-term env (decl-name d)))
				((axiom theorem) (env-thm env (decl-name d)))
				((sort) (env-sort env (decl-name d)))
				(else #f)))

		# x, a step of another unit, is a frozen .mm0 file or declaration env has already
		(define (frozen-in-scope? ctx env x)
			(if (eq? (car x) 'file)
				(env-has-file? env (cadr x))
				(and (symbol? (decl-name x)) (equal? (get (or (ctx-get ctx 'frozen) empty) (decl-name x) #f) x) (in-scope? env x))))

		# x, a declaration or (file PATH NOTATION ...), added to the scope: ctx or a fault
		(define (scope-add ctx x)
			(let ((env (env-step (ctx-get ctx 'env) x)))
				(if (fault? env)
					env
					(pipe ctx (ctx-put 'env env) (ctx-put 'steps (cons x (ctx-get ctx 'steps))) (ctx-put 'fresh #f)))))

		(define (scope-enter ctx unit key)
			(scope-start (ctx-put ctx 'stack (cons (map (λ (f) (ctx-get ctx f)) scope-fields) (or (ctx-get ctx 'stack) '()))) unit key))

		(define (scope-leave ctx)
			(lets ((unit (ctx-get ctx 'unit)) (saved (car (ctx-get ctx 'stack)))
					(ctx (pipe ctx
							(ctx-put 'exports (put (or (ctx-get ctx 'exports) empty) unit (cons (ctx-get ctx 'env) (reverse (cons unit (ctx-get ctx 'order))))))
							(ctx-put 'own (put (or (ctx-get ctx 'own) empty) unit (reverse (ctx-get ctx 'steps))))
							(ctx-put 'unit-options (put (or (ctx-get ctx 'unit-options) empty) unit (ctx-get ctx 'options)))
							(ctx-put 'unit-tactics (put (or (ctx-get ctx 'unit-tactics) empty) unit (ctx-get ctx 'tactics)))
							(ctx-put 'unit-worlds
								(put (or (ctx-get ctx 'unit-worlds) empty) unit
									(if (ctx-get ctx 'dirty) (mm1-world-prune (ctx-get ctx 'world)) (ctx-get ctx 'world))))
							(ctx-put 'stack (cdr (ctx-get ctx 'stack)))
							(ctx-put 'ranked #f))))
				(fold (λ (ctx fv) (ctx-put ctx (car fv) (cdr fv))) ctx (zip cons scope-fields saved))))

		# the tactics ours with those of an import, or a fault when 2 units have 1 of a name
		(define (merge-tactics ours theirs)
			(ff-fold
				(λ (ff name x)
					(let ((old (and (not (fault? ff)) (get ff name #f))))
						(cond
							((fault? ff) ff)
							((and old (not (equal? (car old) (car x))))
								(make-fault 'duplicate #f name (msg "tactic " name " is of " (or (car old) "the program") " and of " (or (car x) "the program"))))
							(else (put ff name x)))))
				ours theirs))

		# the units of unit's closure the scope does not have yet, their own steps added in unit's
		# order: ctx or a fault
		(define (scope-merge ctx unit)
			(lets ((ex (get (ctx-get ctx 'exports) unit #f))
					(tactics (merge-tactics (ctx-get ctx 'tactics) (get (ctx-get ctx 'unit-tactics) unit empty)))
					(ctx (pipe ctx (ctx-put 'ranked #f) (ctx-put 'tactics tactics)
							(ctx-put 'options (ff-fold put (ctx-get ctx 'options) (get (ctx-get ctx 'unit-options) unit empty)))
							(ctx-put 'world
								(mm1-world-merge (ctx-get ctx 'world) (get (ctx-get ctx 'unit-worlds) unit mm1-world-empty)
									(fold (λ (ff u) (put ff u #t)) empty (cdr ex)) unit)))))
				(cond
					((fault? tactics) tactics)
					((ctx-get ctx 'fresh)
						(pipe ctx (ctx-put 'env (car ex)) (ctx-put 'order (reverse (cdr ex)))
							(ctx-put 'in (fold (λ (ff u) (put ff u #t)) empty (cdr ex))) (ctx-put 'fresh #f)))
					(else (fold
						(λ (ctx u)
							(cond
								((fault? ctx) ctx)
								((get (ctx-get ctx 'in) u #f) ctx)
								(else
									# a frozen library's declarations and .mm0 files the scope has already are
									# skipped, as the frozen walk skips them: mm0-rs imports a file once
									(let ((env (fold (λ (env x) (if (or (fault? env) (frozen-in-scope? ctx env x)) env (env-step env x)))
												(ctx-get ctx 'env) (get (ctx-get ctx 'own) u '()))))
										(if (fault? env)
											env
											(pipe ctx (ctx-put 'env env) (ctx-put 'order (cons u (ctx-get ctx 'order))) (ctx-put 'in (put (ctx-get ctx 'in) u #t))))))))
						ctx (cdr ex))))))

		# the store's ranks of the defs in scope set to their ranks in env, if a scope changed since:
		# (values ctx st)
		(define (scope-rank S ctx st)
			(if (ctx-get ctx 'ranked)
				(values ctx st)
				(values (ctx-put ctx 'ranked #t)
					(fold
						(λ (st name)
							(let ((d (ctx-def ctx name)))
								(if (and d (cadr d)) ((store-rank S) st (ctx-head ctx name) (ctx-rank ctx name)) st)))
						st (cadr (env-names (ctx-get ctx 'env)))))))

		(define (add-frozen S ctx st d)
			(let ((name (decl-name d)))
				(case (decl-kind d)
					((term) (values (ctx-add-head ctx name) st))
					((def) (add-def S ctx st d #f))
					((axiom theorem) (lets ((info st (thm-info S st ctx d))) (values (ctx-add-thm ctx name info) st)))
					(else (values ctx st)))))

		# run every declaration in order: (values outcomes entries). outcomes are
		# (NAME proof-or-error steps PUBLIC DECL) for elaborated theorems and errors of other
		# declarations; entries (VIS DECL ITEM) for every declaration, ITEM the MMU item of a frozen one
		# --profile (E9.1): each item's time, from the clock at its start to the next item's, goes to its
		# kind, its unit and, for a theorem, its name. ctx's prof is (TIME KEY KINDS UNITS THEOREMS),
		# KEY (KIND UNIT NAME) of the item running since TIME. The clock reports only: nothing
		# elaborated depends on it
		(define (tick run ctx item)
			(let ((clock (opt run 'clock)))
				(if (not clock)
					ctx
					(lets ((now (clock))
							(p (or (ctx-get ctx 'prof) (list now #f empty empty empty)))
							(key (cadr p))
							(dt (- now (car p)))
							(add (λ (ff k) (put ff k (+ dt (get ff k 0)))))
							(name (and item (cadr item)))
							(unit (and item (symbol? name) (get (opt run 'origin) name #f))))
						(ctx-put ctx 'prof
							(list now
								(and item (list (car item) (if unit (string->symbol unit) 'program) name))
								(if key (add (caddr p) (car key)) (caddr p))
								(if key (add (cadddr p) (cadr key)) (cadddr p))
								(if (and key (eq? (car key) 'theorem)) (add (list-ref p 4) (caddr key)) (list-ref p 4))))))))

		# the store's part of the cached declarations and those of a batch, which waits in ctx's pending
		# (DECL . ENV), ENV the environment it was added to, or #false in a batch, where ctx's ranks it
		# alike, newest first: done before any item that may build in the
		# store, in their order, so the store is as if each was added when it was read; a run whose
		# items are all cached or of batches never does it. → (values ctx st)
		(define (flush-pending S ctx st)
			(let loop ((ps (reverse (or (ctx-get ctx 'pending) '()))) (c ctx) (st st))
				(if (null? ps)
					(values (pipe c (ctx-put 'env (ctx-get ctx 'env)) (ctx-put 'pending '())) st)
					(lets ((c st (add-frozen S (ctx-put c 'env (or (cdr (car ps)) (ctx-get ctx 'env))) st (car (car ps)))))
						(loop (cdr ps) c st)))))

		(define (add-pending ctx d env) (ctx-put ctx 'pending (cons (cons d env) (or (ctx-get ctx 'pending) '()))))

		# --progress N: run's progress (N . SAY), SAY a message thunk's text to stderr; reports only
		(define (progress run text)
			(let ((p (opt run 'progress))) (if p ((cdr p) (text)))))
		(define (progress-every run k text)
			(let ((p (opt run 'progress))) (if (and p (= 0 (remainder k (car p)))) ((cdr p) (text)))))

		# ctx with theorem name counted as proven
		(define (proven run ctx name)
			(if (opt run 'progress)
				(let ((done (+ 1 (or (ctx-get ctx 'proven) 0))))
					(progress-every run done (λ () (msg done " theorems proven, the last " name)))
					(ctx-put ctx 'proven done))
				ctx))

		# --Batches. The run's 'theorem-jobs (core thm-jobs), if any, proves theorems of the program that a
		# generator made ahead: ctx's batch is (TAIL . OUTCOMES), OUTCOMES an ff of theorem name → (STEPS .
		# OUTCOME) for items up to TAIL. These items are declared as others are, but the store's part
		# waits in pending, for a theorem with no outcome, which the run proves

		# a def or theorem given as a value
		(define (value-item? x) (and (memq (car x) '(def theorem)) (pair? (cadddr x))))

		(define (batch-end ctx)
			(let ((env (ctx-get ctx 'env)))
				(pipe ctx (ctx-put 'batch #f)
					(ctx-put 'pending
						(let loop ((ps (or (ctx-get ctx 'pending) '())))
							(if (and (pair? ps) (not (cdr (car ps)))) (cons (cons (car (car ps)) env) (loop (cdr ps))) ps))))))

		# ctx with the batch that items ds are in
		(define (with-batch run ctx ds)
			(lets ((batch (ctx-get ctx 'batch)) (ctx (if (and batch (eq? ds (car batch))) (batch-end ctx) ctx)))
				(if (and (opt run 'theorem-jobs) (pair? ds) (value-item? (car ds)) (not (ctx-get ctx 'unit)) (not (ctx-get ctx 'batch)))
					(lets ((ctx batch hits ((opt run 'theorem-jobs) run ctx ds)))
						(progress run (λ () (msg (- (ff-fold (λ (n k v) (+ n 1)) 0 (cdr batch)) hits) " theorems proven in jobs, " hits " from the result cache")))
						(ctx-put ctx 'batch batch))
					ctx)))

		# (STEPS . OUTCOME) of theorem name in ctx's batch, or #false
		(define (batch-outcome ctx name)
			(let ((batch (ctx-get ctx 'batch))) (and batch (get (cdr batch) name #f))))

		# whether item x leaves the store as it is
		(define (storeless? ctx x)
			(case (car x)
				((cached par tactic enter leave merge generate) #t)
				((def) (and (ctx-get ctx 'batch) #t))
				((theorem) (and (batch-outcome ctx (cadr x)) #t))
				(else #f)))

		# A run makes pieces of its format, mmu or mmb: chunks of MMU, or objects of (out mmb), which are
		# linked to the file. A maker of pieces (MAKE ST FAIL VIS D X P) gives those of declaration D:
		# (values PIECES SHARED ST). X is its frozen item or #false, P a theorem's outcome, else #false;
		# SHARED counts its shared subproofs, ST is the maker's own, #false at first

		(define (proof-names d dummies) (append (map binder-name (caddr d)) (map car (cadddr d)) (map car dummies)))

		# frozen ones are as they were read
		(define (mmu-pieces st fail vis d x p)
			(cond
				(x (values (item-chunks x) 0 st))
				((not p) (values (list (text-bytes (decl-mmu d vis))) 0 st))
				# --negative-control: another file's proof bytes under this statement
				((eq? (car p) ':raw)
					(values (cons (text-bytes (theorem-mmu d vis)) (append (item-proof-chunks (cadr p)) (list decl-end))) 0 st))
				(else
					(lets ((dummies (cadr p)) (head (string-append (theorem-mmu d vis) (sexp-text dummies) "\n"))
							(pieces shared (proof-pieces head (caddr p) (proof-names d dummies))))
						(values (piece-chunks (cons decl-end pieces)) shared st)))))

		# the lookup of (out mmb) in sorts, ff of name → declaration, terms and thms, of name → info
		(define (mmb-lookup sorts terms thms)
			(λ (kind name)
				(case kind
					((sort) (and (get sorts name #f) #t))
					((term) (get terms name #f))
					(else (get thms name #f)))))

		# the sorts and the other logical declarations of ds by name, and the infos of the terms and defs,
		# added to those ffs: (SORTS DECLS TERMS)
		(define (mmb-index ds sorts decls terms)
			(fold
				(λ (sdt d)
					(if (not (logical? d))
						sdt
						(lets ((sorts (car sdt)) (decls (cadr sdt)) (terms (caddr sdt)) (name (decl-name d)))
							(case (decl-kind d)
								((sort) (list (put sorts name d) decls terms))
								((term def) (list sorts (put decls name d) (put terms name (mmb-info #f #f d))))
								(else (list sorts (put decls name d) (del terms name)))))))
				(list sorts decls terms) ds))

		# the maker of mmb-pieces on its state st, (SORTS DECLS THMS ATOMS TERMS): what entries declare by
		# name, the infos of the theorems cited so far, the reader's names and the infos of the terms
		(define (mmb-piece st fail vis d x p)
			(lets ((sorts (car st)) (decls (cadr st)) (atoms (cadddr st)) (terms (list-ref st 4))
					(bindings body (if (or x (not p)) (values '() #f) (share-proof (caddr p) (proof-names d (cadr p)))))
					(pf atoms
						(cond
							(x (item-proof-pair x atoms fail))
							(p (values (list (cadr p) (foldr (λ (b q) (list ':let (car b) (cadr b) q)) body bindings)) atoms))
							(else (values #f atoms))))
					(thms
						(fold
							(λ (thms name)
								(let ((cited (and (not (get thms name #f)) (get decls name #f))))
									(if (and cited (memq (decl-kind cited) '(axiom theorem)))
										(put thms name (mmb-info (mmb-lookup sorts terms empty) fail cited))
										thms)))
							(caddr st) (if pf (mmb-cites (cadr pf) '()) '())))
					(object _ (mmb-compile (mmb-lookup sorts terms thms) fail (mmu-decl d) vis pf)))
				(values (list object) (length bindings) (list sorts decls thms atoms terms))))

		# its state made for the first declaration compiled
		(define (mmb-pieces entries)
			(define (start)
				(let ((sdt (mmb-index (map cadr entries) empty empty empty)))
					(list (car sdt) (cadr sdt) empty empty-atoms (caddr sdt))))
			(λ (st fail vis d x p) (mmb-piece (or st (start)) fail vis d x p)))

		# under the run's 'objects, theorem d's outcome (:proof DUMMIES PROOF) as (:object PIECES SHARED),
		# its MMB object compiled on what pubs declare, so that its proof is not held to the end; the
		# index of pubs and the theorems cited so far are ctx's 'objects, (PUBS SORTS DECLS THMS TERMS). As it
		# was when compiling fails, which entries-pieces then reports: (values outcome ctx)
		(define (early-object ctx pubs vis d out)
			(if (or (error? out) (not (and (pair? out) (eq? (car out) ':proof))))
				(values out ctx)
				(lets ((index (or (ctx-get ctx 'objects) (list '() empty empty empty empty)))
						# pubs grows, and a leave that rewrites it moves the index (objects-moved), so the
						# index's are a tail of them; else it starts again
						(new (let loop ((ps pubs) (acc '()))
								(if (or (null? ps) (eq? ps (car index))) (cons ps acc) (loop (cdr ps) (cons (cadr (car ps)) acc)))))
						(base (if (eq? (car new) (car index)) (cdr index) (list empty empty empty empty)))
						(sdt (mmb-index (cdr new) (car base) (cadr base) (cadddr base)))
						(r (call/cc
								(λ (k)
									(lets ((pieces shared st
												(mmb-piece (list (car sdt) (cadr sdt) (caddr base) empty-atoms (caddr sdt)) (λ (m) (k #f)) (if (eq? vis 'local) 'local 'pub) d #f out)))
										(cons (list ':object pieces shared) (caddr st)))))))
					(values (if r (car r) out) (ctx-put ctx 'objects (list pubs (car sdt) (cadr sdt) (if r (cdr r) (caddr base)) (caddr sdt)))))))

		# ctx's 'objects on new, pubs with the same declarations in the same places
		(define (objects-moved ctx pubs new)
			(let ((index (ctx-get ctx 'objects)))
				(if (or (not (pair? index)) (eq? pubs new))
					ctx
					(let loop ((ps pubs) (ns new))
						(cond
							((eq? ps (car index)) (ctx-put ctx 'objects (cons ns (cdr index))))
							((null? ps) ctx)
							(else (loop (cdr ps) (cdr ns))))))))

		# item x, a theorem, with its MMB object, which stands for its proof: of an earlier run if earlier?, else of a
		# job, which took steps
		(define (with-object x object steps earlier?) (append (take x 5) (list object steps earlier?)))
		(define (kept-object x) (and (pair? (list-tail x 5)) (list-ref x 5)))

		# whether outcome o is of an object of an earlier run
		(define (kept-outcome? o) (or (eq? (cadr o) 'kept) (and (pair? (cadr o)) (eq? (car (cadr o)) ':object) (= (length (cadr o)) 4))))

		(define (run-decls-in run S decls initial)
			(let loop ((ds decls) (ctx (scope-start ctx-empty #f #f)) (st initial) (outs '()) (pubs '()))
				(define flushed
					(let ((ctx (with-batch run ctx ds)))
						(if (and (pair? ds) (pair? (or (ctx-get ctx 'pending) '())) (not (storeless? ctx (car ds))))
							(lets ((ctx st (flush-pending S ctx st))) (cons ctx st))
							(cons ctx st))))
				(define ctx2 (tick run (car flushed) (and (pair? ds) (car ds))))
				(define st2 (cdr flushed))
				(if (null? ds)
					(list (reverse outs) (reverse pubs) (ctx-get ctx2 'prof))
					(lets ((ctx ctx2) (st st2) (item (car ds)) (kind (car item)) (name (cadr item)) (vis (caddr item)) (text (cadddr item))
							(proof (list-ref item 4))
							(only (opt run 'only))
							(text (or (and (eq? name only) (eq? kind 'theorem) (opt run 'statement)) text)))
						(define (stop e)
							(let ((unit (ctx-get ctx 'unit)))
								(list (reverse (cons (if unit (pipe e (error-put 'file unit) (error-put 'line #f)) e) outs)) (reverse pubs) #f)))
						(define (next ctx st outs pubs) (if (eq? name only) (list (reverse outs) (reverse pubs) #f) (loop (cdr ds) ctx st outs pubs)))
						(cond
							((eq? kind 'frozen)
								(let ((r (read-frozen run name vis)))
									(if (error? r)
										(stop r)
										# libraries may share imports, as MM1 files do: a declaration or a
										# .mm0 file the scope has is skipped, one an earlier frozen library
										# brought elsewhere only joins the scope
										(let walk ((xs (car r)) (ctx ctx) (st st) (pubs pubs))
											(if (null? xs)
												(let notes ((fs (cdr r)) (ctx ctx))
													(cond
														((null? fs) (loop (cdr ds) ctx st outs pubs))
														((env-has-file? (ctx-get ctx 'env) (car (car fs))) (notes (cdr fs) ctx))
														(else
															(let ((c (scope-add ctx (cons 'file (car fs)))))
																(if (fault? c)
																	(stop (decl-error run 'statement (string->symbol name) (msg "a notation of " vis ": " (fault-message c))))
																	(notes (cdr fs) c))))))
												(lets ((x (car xs)) (d (item-decl x)) (known (or (ctx-get ctx 'frozen) empty)) (old (get known (item-name x) #f)))
													(cond
														((and old (not (equal? old d))) (stop (decl-error run 'statement (item-name x) "2 frozen libraries declare it differently")))
														((in-scope? (ctx-get ctx 'env) d) (walk (cdr xs) ctx st pubs))
														(else
															(let ((c (scope-add ctx d)))
																(cond
																	((fault? c) (stop (decl-error run 'statement (item-name x) (msg (fault-kind c) ": " (fault-message c)))))
																	# its def ranks in this scope now, as scope-rank sets it
																	(old (walk (cdr xs) (ctx-put c 'ranked #f) st pubs))
																	(else
																		(lets ((ctx st (add-frozen S (ctx-put c 'frozen (put known (item-name x) d)) st d)))
																			(walk (cdr xs) ctx st (cons (list (item-vis x) d x (ctx-get ctx 'unit-key)) pubs))))))))))))))
							((eq? kind 'option) (loop (cdr ds) (ctx-put ctx 'options (put (ctx-get ctx 'options) vis proof)) st outs pubs))
							((eq? kind 'tactic)
								(lets ((tactics (ctx-get ctx 'tactics)) (unit (ctx-get ctx 'unit)) (old (get tactics vis #f))
										(bad (λ (kind message) (stop (decl-error run kind vis message 'file (or unit (opt run 'file)) 'line #f)))))
									(cond
										(old (bad 'statement (msg "a tactic of this name is there already" (if (car old) (msg ", of " (car old)) ""))))
										((not (procedure? proof)) (bad 'syntax "a tactic is a procedure (GOAL CTX ARGS CERT) → (values PRE CERT)"))
										(else (loop (cdr ds) (ctx-put ctx 'tactics (put tactics vis (cons unit proof))) st outs pubs)))))
							((eq? kind 'enter) (loop (cdr ds) (scope-enter ctx name proof) st outs pubs))
							((eq? kind 'leave)
								(lets ((key (ctx-get ctx 'unit-key))
										(new (if (and key (ctx-get ctx 'dirty))
												(map (λ (p) (if (equal? (cadddr p) key) (append (take p 3) (list #f) (list-tail p 4)) p)) pubs)
												pubs)))
									(loop (cdr ds) (objects-moved (scope-leave ctx) pubs new) st outs new)))
							((eq? kind 'lisp)
								(lets ((s (mm1-enter (lisp-state S st ctx (or (ctx-get ctx 'unit) (opt run 'file))) (ctx-get ctx 'world)))
										(r (proof s))
										(world dirty (mm1-leave (result-state r) (ctx-get ctx 'world))))
									(cond
										((not (result-ok? r)) (stop (result-value r)))
										(dirty (loop (cdr ds) (pipe ctx (ctx-put 'world world) (ctx-put 'dirty #t)) (state-get (result-state r) 'st) outs pubs))
										(else (loop (cdr ds) ctx (state-get (result-state r) 'st) outs pubs)))))
							((eq? kind 'merge)
								(let ((c (scope-merge ctx name)))
									(if (fault? c)
										(stop (decl-error run 'statement (string->symbol name) (msg "an import: " (fault-kind c) ": " (fault-message c))))
										(loop (cdr ds) c st outs pubs))))
							# a cache entry, read already when the item has it, or a unit a job elaborated
							# (par-decls): (par UNIT #f "" (PIECES STEPS OUTS SHARED KEY)), its outcomes
							# those of the job
							((memq kind '(cached par))
								(lets ((par (eq? kind 'par))
										(r (if par (cons (car proof) (cadr proof)) proof))
										(outs (if par (append (reverse (caddr proof)) outs) outs)))
									(if (error? r)
										(stop r)
										# its steps as the run that wrote it took them; its pieces go out with
										# its first declaration
										(let walk ((xs (cdr r)) (ctx ctx) (st st) (pubs pubs) (pieces (append (list ':pieces (car r)) (if par (list (cadddr proof)) '()))))
											(lets ((d (and (pair? xs) (cadr (car xs))))
													(c (cond
															((null? xs) ctx)
															((and (memq (decl-kind d) notation-kinds) (not (eq? (decl-kind d) 'delimiter)) (not (env-term (ctx-get ctx 'env) (decl-name d))))
																(make-fault 'notation #f (decl-name d) "not a term"))
															(else (scope-add ctx d)))))
												(cond
													((null? xs)
														(if (or (not pieces) (all (λ (x) (and (bytevector? x) (= (bytevector-length x) 0))) (cadr pieces)))
															(loop (cdr ds) ctx st outs pubs)
															(stop (decl-error run 'syntax (string->symbol name) "a cache entry with output and no declaration"))))
													((fault? c)
														(stop (decl-error run 'statement (decl-name d) (msg "cached: " (fault-kind c) ": " (fault-message c)))))
													((logical? d)
														(let ((ctx (add-pending c d (ctx-get c 'env))))
															(walk (cdr xs) ctx st (cons (list (car (car xs)) d (or pieces '(:pieces ())) kind) pubs) #f)))
													(else (walk (cdr xs) c st pubs pieces))))))))
							((eq? kind 'generate)
								(let ((r (generated (proof (ctx-get ctx 'env) (opt run 'param)))))
									(if (string? r)
										(stop (decl-error run 'syntax 'generate r))
										(begin
											(progress run (λ () (msg "generated " (length (filter value-item? r)) " declarations")))
											(loop (append r (cdr ds)) ctx st outs pubs)))))
							((and (string? text) (string-prefix? "!" text))
								(stop (decl-error run 'syntax name (substring text 1 (string-length text)))))
							((not (memq vis (case kind ((def) '(pub local abstract)) ((theorem) '(pub local)) (else '(pub)))))
								(stop (decl-error run 'syntax name (msg "a " kind " cannot be " vis))))
							(else
							(let* ((env (ctx-get ctx 'env)) (d (if (string? text) (parse-text env text) (check-decl env text))))
								(if (fault? d)
									(stop (decl-error run 'statement name (msg (fault-kind d) ": " (fault-message d) ": " (if (string? text) text (elide 'term text)))))
									(let ((c (scope-add ctx d)))
										(if (fault? c)
											(stop (decl-error run 'statement name (msg (fault-kind c) ": " (fault-message c))))
											(lets ((ctx c)
													(pubs (cons (list vis d #f (ctx-get ctx 'unit-key)) pubs)))
												(case kind
													((term) (loop (cdr ds) (ctx-add-head ctx name) st outs pubs))
													((def)
														(if (ctx-get ctx 'batch)
															(loop (cdr ds) (add-pending ctx d #f) st outs pubs)
															(lets ((ctx st (add-def S ctx st d (memq name (or (opt run 'sealed) '())))))
																(loop (cdr ds) ctx st outs pubs))))
													((axiom)
														(lets ((info st (thm-info S st ctx d))) (loop (cdr ds) (ctx-add-thm ctx name info) st outs pubs)))
													((theorem)
														(cond
															((and only (not (eq? name only)))
																(lets ((info st (thm-info S st ctx d))) (loop (cdr ds) (ctx-add-thm ctx name info) st outs pubs)))
															((batch-outcome ctx name)
																=> (λ (x) (next (proven run (add-pending ctx d #f) name) st (cons (list name (cdr x) (car x) (public d vis) d) outs) pubs)))
															((let ((object (kept-object item))) (and object (mmb-object? object d) object))
																=> (λ (object)
																	(lets ((info st (thm-info S st ctx d)))
																		(next (proven run (ctx-add-thm ctx name info) name) st
																			(cons (list name (append (list ':object (list object) 0) (if (list-ref item 7) '(kept) '())) (list-ref item 6) (public d vis) d) outs) pubs))))
															((let ((theirs (get (opt run 'mm0-decls) name #f)) (ours (public d vis)))
																	(and only ours theirs (not (shape-match? ours theirs))))
																(stop (decl-error run 'statement name "differs from the .mm0's statement")))
															(else
															(lets ((ctx st (scope-rank S ctx st))
																	(proof (if (and (eq? name only) (opt run 'proof)) (car (opt run 'proof)) (car proof)))
																	# --repeat N: N more times first, for timing
																	(st (let again ((k (or (opt run 'repeat) 0)) (st st))
																			(if (= k 0) st (lets ((o n st w (prove run S st ctx d proof))) (again (- k 1) st)))))
																	(out steps st world (prove run S st ctx d proof))
																	(ctx (if world (pipe ctx (ctx-put 'world world) (ctx-put 'dirty #t)) ctx))
																	(out ctx (if (opt run 'objects) (early-object ctx pubs vis d out) (values out ctx)))
																	(info st (thm-info S st ctx d))
																	(ctx (proven run (ctx-add-thm ctx name info) name)))
																(next ctx st (cons (list name out steps (public d vis) d) outs) pubs)))))
													(else (loop (cdr ds) ctx st outs pubs))))))))))))))

		# (values outcomes entries prof), prof as tick keeps it or #false
		(define (run-decls run S decls)
			(let ((r ((store-with S) (λ (st) (run-decls-in run S decls st)))))
				(values (car r) (cadr r) (caddr r))))

		# the pieces of every declaration of entries in run's format: (PIECES DECLARATIONS SHARED UNITS),
		# or a message; done gives the proofs of those that are not frozen
		# UNITS is an ff of cache key → (PIECES STEPS), both reversed, for the units --cache writes: those
		# whose every declaration was elaborated here, not read from a frozen library or the cache;
		# STEPS (VIS DECL) for each declaration and notation. An ITEM (:pieces PIECES [SHARED]) is a cache
		# entry's or a job's, as it is, SHARED its shared subproofs
		(define (entries-pieces run entries done)
			(let ((proofs (fold (λ (ff o) (put ff (car o) (cadr o))) empty done))
					(make (if (eq? (opt run 'format) 'mmb) (mmb-pieces entries) mmu-pieces)))
				(call/cc
					(λ (k)
						(let loop ((es entries) (out '()) (n 0) (shared 0) (units empty) (st #f))
							(if (null? es)
								(list (reverse out) n shared (ff-fold (λ (ff key u) (if (eq? u 'no) ff (put ff key u))) empty units))
								(lets ((vis (car (car es))) (d (cadr (car es))) (x (caddr (car es)))
										(made (and x (eq? (car x) ':pieces)))
										(key (and (string? (cadddr (car es))) (cadddr (car es))))
										(unit (and key (get units key (list '() '()))))
										(p (and (not x) (eq? (decl-kind d) 'theorem) (or (get proofs (decl-name d) #f) (k (msg "no proof of " (decl-name d)))))))
									(cond
										((not (logical? d))
											(loop (cdr es) out n shared
												(if (and key (not (eq? unit 'no))) (put units key (list (car unit) (cons (list vis d) (cadr unit)))) units) st))
										((and (not x) (eq? (decl-kind d) 'def) (not (list-ref d 5)))
											(k (msg "def " (decl-name d) " has no value, which MMU and MMB cannot express")))
										(else
											(lets ((pieces k-shared st
														(cond
															(made (values (cadr x) (if (pair? (cddr x)) (caddr x) 0) st))
															((and (pair? p) (eq? (car p) ':object)) (values (cadr p) (caddr p) st))
															(else (make st k (if (eq? vis 'local) 'local 'pub) d x p)))))
												(loop (cdr es) (append (reverse pieces) out) (+ n 1) (+ shared k-shared)
													(cond
														((not key) units)
														((or x (eq? unit 'no)) (put units key 'no))
														(else (put units key (list (append (reverse pieces) (car unit)) (cons (list vis d) (cadr unit))))))
													st)))))))))))))
