# Proof files (ELABORATOR.md E11.3). A proof file is a ya-lisp program: declarations are forms that
# extend a file value F, which the file threads by name, and other top-level code is ordinary Lisp:
#   (define F (proof-file "x.mm0"))        the .mm0 it proves, relative to the proof file
#   (sort F wff strict provable)
#   (term F im ((p q wff)) wff)
#   (def F [pub|abstract|local] an ((a b wff)) wff #"~(a -> ~b)")
#   (axiom F ax_mp ((a b wff) (_ #"a -> b") (_ #"a")) #"b")
#   (theorem F [pub|local] a1i ((a b wff) (h #"b")) #"a -> b" '(ax_1 h))
#   (delimiter F #"( ~" #") ,")  (prefix F not #"~" 41)  (infixl F an #"/\" 34)  (infixr ...)
#   (coercion F name from to)  (set-option F extra-args PROCEDURE)  (set-option F fuel N)
#   (notation F cab ((bound x set) (ph (wff x))) class (#"{" max) x (#"|" 0) ph (#"}" 0))
#   (frozen F "lib.mmu" ["lib.mm0"])     the declarations of an MMU file, proofs as they are
#   (generate F PROCEDURE)               declarations as values, made from the environment so far
#   (define main (proof-main F))
# A binder group is (x ... SORT), (x ... (SORT DEP ...)), (bound x ... SORT) or a hypothesis
# (NAME #"FORMULA"), _ for no name. Each form becomes the MM0 statement it stands for, parsed and
# checked by (mm0 parse) against the environment so far. A proof is a refine pre-expression or a
# tactic, a procedure from a state to a result (core tactic).
# proof-main checks the public declarations against the .mm0's, in order: a proof file may prove a
# prefix of it. --only NAME elaborates NAME in its context without the declarations after it or the
# .mm0 comparison: a fast loop, not a verdict. The .mm0 and nothing else is read: the program gets sys from main and passes its fs
# to the loader (ED2 revised, LD1). --out FILE.mmb writes the proofs as MMB for mm0-c, with --strip
# without its index, as mmu-mmb.scm makes it of the MMU; --out with any other name writes MMU

(define-library (core file)
	(import (owl toplevel) (owl sexp) (ya store) (ya store reference)
		(mm0 error) (mm0 lex) (mm0 env) (mm0 parse) (mm0 load)
		(core error) (core context) (core conv) (core tactic) (core replay) (core mm1) (core text) (out mmu) (out mmb)
		(only (ya sys) sys-export-keys) (only (ya cache) make-cache cache-lookup cache-store cache-sweep) (core cache)
		(only (ya fasl) fasl-encode fasl-decode-or) (only (ya hash) blake3 hash32 image-hash) (only (ya par) par-dag par-jobs))
	(export
		proof-file unit import-unit sort term def axiom theorem delimiter prefix infixl infixr coercion notation set-option frozen generate
		lisp-step
		proof-main
		refine by focus have get-goals traced tac-then tac-orelse tac-bind tac-return tac-fail)
	(begin
		(define (msg* parts)
			(fold (λ (acc x) (string-append acc (if (string? x) x (list->string (render x '()))))) "" parts))

		(define (msg . parts) (msg* parts))

		# --The file value

		# decls, newest first: (KIND NAME VISIBILITY TEXT PROOF), TEXT the MM0 statement or ! and an
		# error; PROOF of a theorem is (PROOF . BINDER-FORMS)
		(define (proof-file mm0)
			(list->ff (list (cons 'mm0 mm0) (cons 'decls '()))))

		(define (add-decl f kind name vis text proof)
			(put f 'decls (cons (list kind name vis text proof) (get f 'decls '()))))

		(define (unit name) (put (proof-file #f) 'name name))

		(define (with-unit f g)
			(add-decl f 'unit (get g 'name #f) #f (reverse (get g 'decls '())) g))

		(define-syntax import-unit
			(syntax-rules ()
				((import-unit f g) (define f (with-unit f g)))))

		# the declarations of f in order, imported units inlined, and an ff of declaration name → the
		# unit it is in. Where a unit is first imported, its items are (enter NAME #f "" KEY) ...
		# (leave NAME #f "" #f), KEY its cache entry or #false; every import of it is then
		# (merge NAME #f "" #f) in the importing unit, which is elaborated against its imports only
		(define (file-decls f keys)
			(let loop ((items (reverse (get f 'decls '()))) (unit (get f 'name #f)) (seen empty) (out '()) (origin empty)
					(k (λ (seen out origin) (values (reverse out) origin))))
				(cond
					((null? items) (k seen out origin))
					((eq? (car (car items)) 'unit)
						(lets ((item (car items)) (name (cadr item)) (merge (list 'merge name #f "" #f)))
							(if (get seen name #f)
								(loop (cdr items) unit seen (cons merge out) origin k)
								(loop (cadddr item) name (put seen name #t) (cons (list 'enter name #f "" (get keys (list-ref item 4) #f)) out) origin
									(λ (seen out origin) (loop (cdr items) unit seen (cons merge (cons (list 'leave name #f "" #f) out)) origin k))))))
					(else
						(loop (cdr items) unit seen (cons (car items) out)
							(if (and unit (symbol? (cadr (car items)))) (put origin (cadr (car items)) unit) origin) k)))))

		# an option holds from here on in the unit and in the units importing it, as an MM1 global
		(define-syntax set-option
			(syntax-rules ()
				((set-option f key value) (define f (add-decl f 'option #f 'key "" value)))))

		(define (word x) (if (string? x) x (list->string (render x '()))))

		(define (formula s k)
			(cond
				((not (string? s)) (k (msg "not a formula: " s)))
				((memv #\$ (string->list s)) (k (msg "a formula with $: " s)))
				(else (string-append "$ " s " $"))))

		# the MM0 text of binder groups, or an error message
		(define (binders-text groups)
			(call/cc
				(λ (k)
					(define (bad g) (k (msg "not a binder group: " g)))
					(define (names xs) (if (all symbol? xs) (join " " (map word xs)) (bad xs)))
					(define (type t)
						(cond
							((symbol? t) (word t))
							((and (pair? t) (all symbol? t)) (join " " (map word t)))
							(else (bad t))))
					(if (not (list? groups)) (bad groups))
					(join " "
						(map
							(λ (g)
								(cond
									((not (and (list? g) (>= (length g) 2))) (bad g))
									((string? (cadr g))
										(if (and (= (length g) 2) (symbol? (car g))) (string-append "(" (word (car g)) ": " (formula (cadr g) k) ")") (bad g)))
									((and (eq? (car g) 'bound) (>= (length g) 3))
										(let ((r (reverse (cdr g)))) (string-append "{" (names (reverse (cdr r))) ": " (type (car r)) "}")))
										((and (eq? (car g) 'dummy) (>= (length g) 3))
											(let ((r (reverse (cdr g))))
												(names (reverse (cdr r)))
												(string-append "(" (join " " (map (λ (x) (string-append "." (word x))) (reverse (cdr r)))) ": " (type (car r)) ")")))
									(else
										(let ((r (reverse g))) (string-append "(" (names (reverse (cdr r))) ": " (type (car r)) ")")))))
							groups)))))

		(define (formula-text s) (call/cc (λ (k) (formula s k))))

		(define (statement . parts)
			(if (any (λ (p) (and (string? p) (> (string-length p) 0) (eq? (string-ref p 0) #\!))) parts)
				(car (filter (λ (p) (and (string? p) (> (string-length p) 0) (eq? (string-ref p 0) #\!))) parts))
				(string-append (join " " parts) ";")))

		# texts that are messages start with ! after the checks below
		(define (checked t) (if (and (string? t) (or (string-prefix? "$ " t) (string-prefix? "(" t) (string-prefix? "{" t) (equal? t ""))) t (string-append "!" t)))

		(define (assert-text kind name binders stmt)
			(let ((b (binders-text binders)) (f (formula-text stmt)))
				(statement kind (word name) (checked b) (string-append ": " (if (string-prefix? "$ " f) f (string-append "!" f))))))

		(define-syntax theorem
			(syntax-rules (pub local)
				((theorem f pub name binders stmt proof)
					(define f (add-decl f 'theorem 'name 'pub (assert-text "theorem" 'name 'binders stmt) (cons proof 'binders))))
				((theorem f local name binders stmt proof)
					(define f (add-decl f 'theorem 'name 'local (assert-text "theorem" 'name 'binders stmt) (cons proof 'binders))))
				((theorem f name binders stmt proof)
					(define f (add-decl f 'theorem 'name 'local (assert-text "theorem" 'name 'binders stmt) (cons proof 'binders))))))

		(define-syntax axiom
			(syntax-rules ()
				((axiom f name binders stmt)
					(define f (add-decl f 'axiom 'name 'pub (assert-text "axiom" 'name 'binders stmt) #f)))))

		(define (type-text ret)
			(cond
				((symbol? ret) (word ret))
				((and (pair? ret) (all symbol? ret)) (join " " (map word ret)))
				(else (string-append "!not a sort: " (word ret)))))

		(define (def-text name binders ret value)
			(let ((b (binders-text binders)) (v (if value (formula-text value) "")))
				(statement "def" (word name) (checked b) (string-append ": " (type-text ret))
					(cond ((not value) "") ((string-prefix? "$ " v) (string-append "= " v)) (else (string-append "!" v))))))

		(define-syntax def
			(syntax-rules (pub abstract local)
				((def f pub name binders ret value) (define f (add-decl f 'def 'name 'pub (def-text 'name 'binders 'ret value) #f)))
				((def f abstract name binders ret value) (define f (add-decl f 'def 'name 'abstract (def-text 'name 'binders 'ret value) #f)))
				((def f local name binders ret value) (define f (add-decl f 'def 'name 'local (def-text 'name 'binders 'ret value) #f)))
				((def f name binders ret value) (define f (add-decl f 'def 'name 'pub (def-text 'name 'binders 'ret value) #f)))
				((def f name binders ret) (define f (add-decl f 'def 'name 'pub (def-text 'name 'binders 'ret #f) #f)))))

		(define-syntax term
			(syntax-rules ()
				((term f name binders ret)
					(define f (add-decl f 'term 'name 'pub (statement "term" (word 'name) (checked (binders-text 'binders)) (string-append ": " (type-text 'ret))) #f)))))

		(define-syntax sort
			(syntax-rules ()
				((sort f name mod ...)
					(define f (add-decl f 'sort 'name 'pub (statement (join " " (map word '(mod ... sort name)))) #f)))))

		(define (notation-text kind name token prec)
			(let ((t (formula-text token)))
				(statement kind (string-append (word name) ":") (if (string-prefix? "$ " t) (string-append "$" token "$") (string-append "!" t))
					"prec" (word prec))))

		(define-syntax prefix
			(syntax-rules () ((prefix f name token prec) (define f (add-decl f 'prefix 'name 'pub (notation-text "prefix" 'name token 'prec) #f)))))
		(define-syntax infixl
			(syntax-rules () ((infixl f name token prec) (define f (add-decl f 'infixl 'name 'pub (notation-text "infixl" 'name token 'prec) #f)))))
		(define-syntax infixr
			(syntax-rules () ((infixr f name token prec) (define f (add-decl f 'infixr 'name 'pub (notation-text "infixr" 'name token 'prec) #f)))))
		(define-syntax coercion
			(syntax-rules ()
				((coercion f name from to)
					(define f (add-decl f 'coercion 'name 'pub (statement "coercion" (string-append (word 'name) ":") (word 'from) ">" (word 'to)) #f)))))

		# notation NAME BINDERS: SORT = LITERAL ...; a literal is a variable or (#"TOKEN" PREC)
		(define (general-notation-text name binders ret lits)
			(define (lit x)
				(cond
					((symbol? x) (word x))
					((and (list? x) (= (length x) 2) (string? (car x)))
						(let ((t (formula-text (car x))))
							(if (string-prefix? "$ " t) (string-append "($" (car x) "$:" (word (cadr x)) ")") (string-append "!" t))))
					(else (string-append "!not a notation literal: " (word x)))))
			(let* ((ls (map lit lits)) (bad (find (λ (l) (string-prefix? "!" l)) ls)))
				(statement "notation" (word name) (checked (binders-text binders)) (string-append ": " (type-text ret)) "="
					(or bad (join " " ls)))))

		(define-syntax notation
			(syntax-rules ()
				((notation f name binders ret lit ...)
					(define f (add-decl f 'notation 'name 'pub (general-notation-text 'name 'binders 'ret '(lit ...)) #f)))))

		(define (delimiter-text left right)
			(statement "delimiter" (string-append "$ " left " $") (if right (string-append "$ " right " $") "")))

		# the declarations of an MMU file, frozen: statements read, proofs kept as text; with a .mm0,
		# their public ones must be its declarations and its notations come along
		(define-syntax frozen
			(syntax-rules ()
				((frozen f mmu) (define f (add-decl f 'frozen mmu #f "" #f)))
				((frozen f mmu mm0) (define f (add-decl f 'frozen mmu mm0 "" #f)))))


		# MM1 Lisp a file runs between its declarations (ELABORATOR.md E12.4): TACTIC on a state with
		# no goals, its Lisp world the run's from here on
		(define-syntax lisp-step
			(syntax-rules ()
				((lisp-step f tactic) (define f (add-decl f 'lisp #f #f "" tactic)))))

		# declarations as values (ELABORATOR.md E6.1): (proc ENV PARAM) gets the environment so far and --param (or #false) and returns
		# ((VIS DECL PROOF) ...), DECL a def or theorem as (mm0 env) has it, terms as S-expressions,
		# PROOF a refine pre-expression or a tactic for a theorem, #false for a def. They are checked
		# (check-decl) and elaborated as if written at this place; nothing is printed and re-parsed
		(define-syntax generate
			(syntax-rules ()
				((generate f proc) (define f (add-decl f 'generate #f 'pub "" proc)))))

		(define-syntax delimiter
			(syntax-rules ()
				((delimiter f left right) (define f (add-decl f 'delimiter #f 'pub (delimiter-text left right) #f)))
				((delimiter f both) (define f (add-decl f 'delimiter #f 'pub (delimiter-text both #f) #f)))))

		# --Elaboration

		# a run: the options of the command line and what the file sets
		(define (opt run k) (get run k #f))

		(define (split-lines s)
			(let loop ((cs (string->list s)) (cur '()) (out '()))
				(cond
					((null? cs) (reverse (cons (list->string (reverse cur)) out)))
					((eq? (car cs) #\newline) (loop (cdr cs) '() (cons (list->string (reverse cur)) out)))
					(else (loop (cdr cs) (cons (car cs) cur) out)))))

		(define (words s)
			(let loop ((cs (string->list s)) (cur '()) (out '()))
				(define (flush) (if (null? cur) out (cons (list->string (reverse cur)) out)))
				(cond
					((null? cs) (reverse (flush)))
					((memq (car cs) '(#\space #\tab)) (loop (cdr cs) '() (flush)))
					(else (loop (cdr cs) (cons (car cs) cur) out)))))

		(define declaration-heads '("(sort" "(term" "(def" "(axiom" "(theorem" "(prefix" "(infixl" "(infixr" "(coercion"))

		# line of the first declaration form (KIND F [VIS] NAME ...) per name, from the source text
		(define (form-lines text)
			(let loop ((ls (split-lines text)) (i 1) (out empty))
				(if (null? ls)
					out
					(let ((ws (words (car ls))))
						(loop (cdr ls) (+ i 1)
							(if (and (>= (length ws) 3) (member (car ws) declaration-heads))
								(let* ((rest (cddr ws)) (name (if (and (member (car rest) '("pub" "local" "abstract")) (pair? (cdr rest))) (cadr rest) (car rest)))
										(key (string->symbol name)))
									(if (get out key #f) out (put out key i)))
								out))))))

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
					(let ((vars (if (= (length d) 6) (binders-ok (caddr d)) 'bad)))
						(cond
							((eq? vars 'bad) (bad "not a def: " d))
							((fault? vars) vars)
							((pair? (list-ref d 4)) (bad "definitions with dummy variables are not supported yet"))
							((not (and (list? (cadddr d)) (= (length (cadddr d)) 2) (env-sort env (car (cadddr d))))) (bad "not a type: " (cadddr d)))
							((not (list-ref d 5)) d)
							(else
								(let ((s (expr-sort env vars (list-ref d 5))))
									(cond
										((string? s) (bad s))
										((eq? s (car (cadddr d))) d)
										(else (bad "the value has sort " s ", not " (car (cadddr d))))))))))
				(else
					(let ((vars (if (= (length d) 5) (binders-ok (caddr d)) 'bad)))
						(cond
							((eq? vars 'bad) (bad "not a theorem: " d))
							((fault? vars) vars)
							((not (and (list? (cadddr d)) (all (λ (h) (and (list? h) (= (length h) 2) (symbol? (car h)))) (cadddr d))))
								(bad "not a hypothesis list: " (cadddr d)))
							(else
								(let ((m (any (λ (e) (provable e vars)) (append (map cadr (cadddr d)) (list (list-ref d 4))))))
									(if m (bad m) d))))))))

		# a generator's result as declaration items, or a message
		(define (generated r)
			(if (not (and (list? r) (all (λ (x) (and (list? x) (= (length x) 3) (pair? (cadr x)) (memq (car (cadr x)) '(def theorem)) (pair? (cdr (cadr x))))) r)))
				(msg "a generator returns ((VIS DECL PROOF) ...), not " (elide 'term r))
				(map (λ (x) (list (car (cadr x)) (cadr (cadr x)) (car x) (cadr x) (if (eq? (car (cadr x)) 'theorem) (cons (caddr x) '()) #f))) r)))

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
		(define (elaborate run S st ctx d proof)
			(lets ((name (decl-name d)) (args (list-ref d 2)) (hyps (list-ref d 3)) (concl (list-ref d 4))
					(mark st ((store-checkpoint S) st))
					(options (ctx-get ctx 'options))
					(st ((store-set-fuel S) st (or (opt run 'fuel) (get options 'fuel #f) default-fuel)))
					(unit (ctx-get ctx 'unit))
					(extra (and (not (opt run 'no-extra-args)) (get options 'extra-args #f)))
					(world (ctx-get ctx 'world))
					(s (mm1-enter (start-state S st ctx name (or unit (opt run 'file)) (and (not unit) (get (opt run 'lines) name #f)) args hyps concl extra) world))
					(steps0 (state-get s 'steps0))
					(tac (if (procedure? proof) proof (refine proof)))
					(r ((traced (list 'theorem name) tac) s))
					(world dirty (mm1-leave (result-state r) world))
					(r (if (result-ok? r) (extract (result-state r)) r))
					(st (state-get (result-state r) 'st))
					(steps (- (car ((store-stats S) st)) steps0))
					(st ((store-rollback S) st mark)))
				(if (not (result-ok? r))
					(values (result-value r) steps st #f)
					(values (checked run ctx d (state-get (result-state r) 'dummies) (result-value r)) steps st (and dirty world)))))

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

		# a theorem's proof: a refine term or tactic is elaborated; (:exact DUMMIES PROOF), the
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

		(define (directory-of path)
			(let ((parts (split-char path #\/)))
				(if (null? (cdr parts)) "." (join "/" (reverse (cdr (reverse parts)))))))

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

		(define step-kinds '(sort term def axiom theorem delimiter prefix infixl infixr coercion notation))

		# a cached step (VIS DECL), as far as scope-add and add-frozen take it apart
		(define (cached-step? s)
			(define (size? xs n) (and (list? xs) (= (length xs) n)))
			(define (each? p xs) (and (list? xs) (all p xs)))
			(define (expr? x) (or (symbol? x) (and (pair? x) (symbol? (car x)) (each? expr? (cdr x)))))
			(define (binder? b) (and (size? b 4) (memq (car b) '(reg bound)) (symbol? (cadr b)) (symbol? (caddr b)) (each? symbol? (cadddr b))))
			(define (type? t) (and (size? t 2) (symbol? (car t)) (each? symbol? (cadr t))))
			(define (prec? p) (or (eq? p 'max) (and (integer? p) (<= 0 p) (< p 65535))))
			(define (byte? x) (and (integer? x) (<= 0 x) (< x 256)))
			(define (lit? x) (and (pair? x) (case (car x)
				((var) (and (size? x 2) (symbol? (cadr x))))
				((const) (and (size? x 3) (symbol? (cadr x)) (prec? (caddr x)))) (else #f))))
			(and (size? s 2) (let ((d (cadr s)))
				(and (list? d) (pair? d) (pair? (cdr d))
					(memq (car s) (case (car d) ((def) '(pub abstract local)) ((theorem) '(pub local)) (else '(pub))))
					(or (eq? (car d) 'delimiter) (symbol? (cadr d)))
					(case (car d)
						((sort) (and (size? d 3) (each? (λ (m) (memq m '(pure strict provable free))) (caddr d))))
						((term) (and (size? d 4) (each? binder? (caddr d)) (type? (cadddr d))))
						((def) (and (size? d 6) (each? binder? (caddr d)) (type? (cadddr d))
							(each? (λ (b) (and (size? b 2) (all symbol? b))) (list-ref d 4)) (or (not (list-ref d 5)) (expr? (list-ref d 5)))))
						((axiom theorem) (and (size? d 5) (each? binder? (caddr d))
							(each? (λ (h) (and (size? h 2) (symbol? (car h)) (expr? (cadr h)))) (cadddr d)) (expr? (list-ref d 4))))
						((delimiter) (and (size? d 3) (each? byte? (cadr d)) (or (not (caddr d)) (each? byte? (caddr d)))))
						((infixl infixr prefix) (and (size? d 4) (symbol? (caddr d)) (prec? (cadddr d))))
						((coercion) (and (size? d 4) (symbol? (caddr d)) (symbol? (cadddr d))))
						((notation) (and (size? d 5) (each? binder? (caddr d)) (type? (cadddr d))
							(pair? (list-ref d 4)) (each? lit? (list-ref d 4)) (eq? 'const (caar (list-ref d 4)))))
						(else #f))))))

		# p from the directory dir, both normalized, as ../ and names
		(define (relative-path dir p)
			(let loop ((ds (if (equal? dir ".") '() (split-char dir #\/))) (ps (split-char p #\/)))
				(if (and (pair? ds) (pair? (cdr ps)) (equal? (car ds) (car ps)))
					(loop (cdr ds) (cdr ps))
					(join "/" (append (map (λ (d) "..") ds) ps)))))

		(define (read-entry cache key)
			(let ((v (cache-lookup cache key #f)))
				(and (list? v) (= (length v) 3) (equal? key (car v))
					(list? (caddr v)) (all bytevector? (caddr v))
					(equal? (cadr v) (blake3 (caddr v))) (fasl-decode-or (caddr v) #f))))

		(define (write-entry cache key value)
			(let ((blob (fasl-encode value))) (cache-store cache key (list key (blake3 blob) blob))))

		# the declarations of the .mm0 at path and its imports, flat: (values DECLS #true), or
		# (values '() PROBLEM) as load-file has it. With a memo directory (the result cache's),
		# MEMO/mm0/KEY keeps them with the BLAKE3 of every file the load read, named from path's
		# directory, KEY of path's text: a load whose files are the same is not parsed again
		(define (load-mm0 fs memo build path)
			(lets ((dir (directory-of path))
					(bv (and memo (read-file-chunks fs path)))
					(entries (and bv (make-cache fs memo)))
					(key (and bv (string-append "mm0/" (hash32 (blake3 (fasl-encode (list "ya-elab mm0 3" (image-hash) build (blake3 bv))))))))
					(old (and key (read-entry entries key)))
					(hash-of (λ (rel) (let ((c (read-file-chunks fs (normalize-path (string-append dir "/" rel))))) (and c (blake3 c))))))
				(if (and (pair? old) (list? (car old)) (list? (cdr old))
						(all (λ (x) (and (pair? x) (string? (car x)) (equal? (hash-of (car x)) (cdr x)))) (car old))
						(all (λ (d) (and (list? d) (pair? d) (pair? (cdr d)) (or (memq (car d) '(input output)) (cached-step? (list 'pub d))))) (cdr old)))
					(values (cdr old) #t)
					(lets ((loaded cache atoms (load-file fs empty-cache empty-atoms path)))
						(if (not (pair? loaded))
							(values '() loaded)
							(let ((decls (flat-decls loaded cache)))
								(if key
									(write-entry entries key
										(cons (map (λ (f) (let ((rel (relative-path dir (symbol->string f)))) (cons rel (hash-of rel)))) (env-files (car loaded))) decls)))
								(values decls #t)))))))

		# def d, which the environment in scope has, added to ctx with its head: (values ctx st). Its
		# value, if it has one and is not sealed, is the head's body in the store, the dummies formals
		# after the arguments, so each unfolding gets fresh metavariables for them; it ranks as in scope
		(define (add-def S ctx st d sealed)
			(lets ((name (decl-name d)) (args (list-ref d 2)) (dummies (list-ref d 4)) (value (list-ref d 5))
					(ctx (ctx-add-head ctx name)))
				(if (or (not value) sealed)
					(values (ctx-add-def ctx name (list args #f dummies)) st)
					(lets ((vars st (binder-vars S st (append args (map (λ (x) (list 'bound (car x) (cadr x) '())) dummies)) (store-formal S)))
							(body st (build S st ctx value vars))
							(st ((store-define S) st (ctx-head ctx name) body))
							(st ((store-rank S) st (ctx-head ctx name) (ctx-rank ctx name))))
						(values (ctx-add-def ctx name (list args value dummies)) st)))))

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
		#   world    the Lisp world of (core mm1), each import's over it (mm1-world-merge); unit-worlds
		#            unit → its world at its end
		#   dirty    whether the unit changed its world: its MM1 Lisp ran effects that later units may
		#            see, so the result cache cannot stand for it and gets no entry of it
		(define scope-fields '(env unit unit-key steps order in fresh options world dirty))

		(define (scope-start ctx unit key)
			(pipe ctx (ctx-put 'env env-empty) (ctx-put 'unit unit) (ctx-put 'unit-key key) (ctx-put 'steps '()) (ctx-put 'options empty)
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
							(ctx-put 'unit-worlds
								(put (or (ctx-get ctx 'unit-worlds) empty) unit
									(if (ctx-get ctx 'dirty) (mm1-world-prune (ctx-get ctx 'world)) (ctx-get ctx 'world))))
							(ctx-put 'stack (cdr (ctx-get ctx 'stack)))
							(ctx-put 'ranked #f))))
				(fold (λ (ctx fv) (ctx-put ctx (car fv) (cdr fv))) ctx (zip cons scope-fields saved))))

		# the units of unit's closure the scope does not have yet, their own steps added in unit's
		# order: ctx or a fault
		(define (scope-merge ctx unit)
			(lets ((ex (get (ctx-get ctx 'exports) unit #f))
					(ctx (pipe ctx (ctx-put 'ranked #f)
							(ctx-put 'options (ff-fold put (ctx-get ctx 'options) (get (ctx-get ctx 'unit-options) unit empty)))
							(ctx-put 'world
								(mm1-world-merge (ctx-get ctx 'world) (get (ctx-get ctx 'unit-worlds) unit mm1-world-empty)
									(fold (λ (ff u) (put ff u #t)) empty (cdr ex)) unit)))))
				(if (ctx-get ctx 'fresh)
					(pipe ctx (ctx-put 'env (car ex)) (ctx-put 'order (reverse (cdr ex)))
						(ctx-put 'in (fold (λ (ff u) (put ff u #t)) empty (cdr ex))) (ctx-put 'fresh #f))
					(fold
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
						ctx (cdr ex)))))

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

		# the store's part of the cached declarations, which waits in ctx's pending (DECL . ENV), ENV
		# the environment it was added to, newest first: done before any item that may build in the
		# store, in their order, so the store is as if each was added when it was read; a run whose
		# items are all cached never does it. → (values ctx st)
		(define (flush-pending S ctx st)
			(let loop ((ps (reverse (or (ctx-get ctx 'pending) '()))) (c ctx) (st st))
				(if (null? ps)
					(values (pipe c (ctx-put 'env (ctx-get ctx 'env)) (ctx-put 'pending '())) st)
					(lets ((c st (add-frozen S (ctx-put c 'env (cdr (car ps))) st (car (car ps)))))
						(loop (cdr ps) c st)))))

		(define (run-decls-in run S decls initial)
			(let loop ((ds decls) (ctx (scope-start ctx-empty #f #f)) (st initial) (outs '()) (pubs '()))
				(define flushed
					(if (and (pair? ds) (pair? (or (ctx-get ctx 'pending) '())) (not (memq (car (car ds)) '(cached par enter leave merge))))
						(lets ((ctx st (flush-pending S ctx st))) (cons ctx st))
						(cons ctx st)))
				(define ctx2 (tick run (car flushed) (and (pair? ds) (car ds))))
				(define st2 (cdr flushed))
				(if (null? ds)
					(list (reverse outs) (reverse pubs) (ctx-get ctx2 'prof))
					(lets ((ctx ctx2) (st st2) (item (car ds)) (kind (car item)) (name (cadr item)) (vis (caddr item)) (text (cadddr item))
							(proof (list-ref item 4))
							(only (opt run 'only))
							(text (if (and (eq? name only) (opt run 'statement) (eq? kind 'theorem))
									(assert-text "theorem" name (opt run 'binders) (opt run 'statement))
									text)))
						(define (stop e) (list (reverse (cons e outs)) (reverse pubs) #f))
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
							((eq? kind 'enter) (loop (cdr ds) (scope-enter ctx name proof) st outs pubs))
							((eq? kind 'leave)
								(let ((key (ctx-get ctx 'unit-key)))
									(loop (cdr ds) (scope-leave ctx) st outs
										(if (and key (ctx-get ctx 'dirty))
											(map (λ (p) (if (equal? (cadddr p) key) (append (take p 3) (list #f) (list-tail p 4)) p)) pubs)
											pubs))))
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
														(let ((ctx (ctx-put c 'pending (cons (cons d (ctx-get c 'env)) (or (ctx-get c 'pending) '())))))
															(walk (cdr xs) ctx st (cons (list (car (car xs)) d (or pieces '(:pieces ())) kind) pubs) #f)))
													(else (walk (cdr xs) c st pubs pieces))))))))
							((eq? kind 'generate)
								(let ((r (generated (proof (ctx-get ctx 'env) (opt run 'param)))))
									(if (string? r)
										(stop (decl-error run 'syntax 'generate r))
										(loop (append r (cdr ds)) ctx st outs pubs))))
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
														(lets ((ctx st (add-def S ctx st d (memq name (or (opt run 'sealed) '())))))
															(loop (cdr ds) ctx st outs pubs)))
													((axiom)
														(lets ((info st (thm-info S st ctx d))) (loop (cdr ds) (ctx-add-thm ctx name info) st outs pubs)))
													((theorem)
														(cond
															((and only (not (eq? name only)))
																(lets ((info st (thm-info S st ctx d))) (loop (cdr ds) (ctx-add-thm ctx name info) st outs pubs)))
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
																	(info st (thm-info S st ctx d)))
																(next (ctx-add-thm ctx name info) st (cons (list name out steps (public d vis) d) outs) pubs)))))
													(else (loop (cdr ds) ctx st outs pubs))))))))))))))

		# (values outcomes entries prof), prof as tick keeps it or #false
		(define (run-decls run S decls)
			(let ((r ((store-with S) (λ (st) (run-decls-in run S decls st)))))
				(values (car r) (cadr r) (caddr r))))

		(define (publics entries)
			(fold (λ (out e) (let ((p (public (cadr e) (car e)))) (if (and p (logical? p)) (cons p out) out))) '() (reverse entries)))

		# the public declarations of entries against the .mm0's, as mm0-c compares them: sorts, terms,
		# defs, axioms and theorems in order, up to names. Errors, and how many are proved: those before the
		# first failed theorem
		(define (compare-mm0 run entries theirs failed)
			(let loop ((ours (publics entries)) (theirs (filter logical? theirs)) (n 0) (proving #t))
				(cond
					((null? ours) (values '() n))
					((null? theirs)
						(values (list (decl-error run 'statement (decl-name (car ours)) "a public declaration the .mm0 does not have")) n))
					((shape-match? (car ours) (car theirs))
						(let ((proving (and proving (not (get failed (decl-name (car ours)) #f)))))
							(loop (cdr ours) (cdr theirs) (if proving (+ n 1) n) proving)))
					(else
						(values
							(list (decl-error run 'statement (decl-name (car ours))
									(msg "differs from the .mm0, which has " (decl-kind (car theirs)) " " (decl-name (car theirs)) " here")))
							n)))))

		# --Output

		(define (binders-sexp args) (map (λ (b) (list (binder-name b) (binder-sort b) (binder-deps b))) args))

		# a theorem as MMU writes it, on 1 line
		(define (mmu-line d vis proof)
			(sexp-text
				(append (if (eq? vis 'pub) (list 'theorem) (list 'local 'theorem))
					(list (decl-name d) (binders-sexp (list-ref d 2)) (list-ref d 3) (list-ref d 4) (cadr proof) (caddr proof)))))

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
					(lets ((dummies (cadr p)) (chars shared (proof-mmu (caddr p) (proof-names d dummies))))
						(values (append (chars-chunks (string-append (theorem-mmu d vis) (sexp-text dummies) "\n") chars) (list decl-end)) shared st)))))

		# the lookup of (out mmb) in sorts and decls, ffs of name → declaration, and thms, of name → info
		(define (mmb-lookup sorts decls thms fail)
			(define (lookup kind name)
				(case kind
					((sort) (and (get sorts name #f) #t))
					((term)
						(let ((d (get decls name #f)))
							(and d (memq (decl-kind d) '(term def)) (mmb-info lookup fail d))))
					(else (get thms name #f))))
			lookup)

		# the maker's state, made for the first declaration compiled, is (SORTS DECLS THMS ATOMS): what
		# entries declare by name, the infos of the theorems cited so far and the reader's names
		(define (mmb-pieces entries)
			(define (start)
				(let loop ((ds (map cadr entries)) (sorts empty) (decls empty))
					(cond
						((null? ds) (list sorts decls empty empty-atoms))
						((not (logical? (car ds))) (loop (cdr ds) sorts decls))
						((eq? (decl-kind (car ds)) 'sort) (loop (cdr ds) (put sorts (decl-name (car ds)) (car ds)) decls))
						(else (loop (cdr ds) sorts (put decls (decl-name (car ds)) (car ds)))))))
			(λ (st fail vis d x p)
				(lets ((st (or st (start))) (sorts (car st)) (decls (cadr st)) (atoms (cadddr st))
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
											(put thms name (mmb-info (mmb-lookup sorts decls empty fail) fail cited))
											thms)))
								(caddr st) (if pf (mmb-cites (cadr pf) '()) '())))
						(object _ (mmb-compile (mmb-lookup sorts decls thms fail) fail (mmu-decl d) vis pf)))
					(values (list object) (length bindings) (list sorts decls thms atoms)))))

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
														(if made
															(values (cadr x) (if (pair? (cddr x)) (caddr x) 0) st)
															(make st k (if (eq? vis 'local) 'local 'pub) d x p))))
												(loop (cdr es) (append (reverse pieces) out) (+ n 1) (+ shared k-shared)
													(cond
														((not key) units)
														((or x (eq? unit 'no)) (put units key 'no))
														(else (put units key (list (append (reverse pieces) (car unit)) (cons (list vis d) (cadr unit))))))
													st)))))))))))

		# the file of entries in run's format: (CHUNKS DECLARATIONS SHARED), or a message, which says when
		# the declaration that does not link was read from the cache
		(define (output run entries done)
			(let ((r (entries-pieces run entries done)))
				(define (cached? name)
					(any (λ (e) (and (eq? (cadddr e) 'cached) (logical? (cadr e)) (eq? (decl-name (cadr e)) name))) entries))
				(if (or (string? r) (eq? (opt run 'format) 'mmu))
					r
					(let ((mmb
								(call/cc
									(λ (k)
										(mmb-link (car r) (opt run 'strip)
											(λ (m name)
												(k
													(if (cached? name)
														(msg m "; " name " is from the result cache " (opt run 'cache)
															": run with no cache, or delete that directory to have it made again")
														m))))))))
						(if (string? mmb) mmb (cons mmb (cdr r)))))))

		# x, read from the cache, is (PIECES . STEPS) with pieces of run's format for the steps
		(define (unit-entry? run x)
			(and (pair? x) (list? (car x)) (list? (cdr x)) (all cached-step? (cdr x))
				(if (eq? (opt run 'format) 'mmu)
					(all bytevector? (car x))
					(let ((ds (filter logical? (map cadr (cdr x)))))
						(and (= (length (car x)) (length ds)) (all (λ (p) (mmb-object? (car p) (cdr p))) (zip cons (car x) ds)))))))

		(define (strip-conv p)
			(cond
				((not (pair? p)) p)
				((eq? (car p) ':conv) (strip-conv (cadddr p)))
				(else (cons (car p) (cons (cadr p) (map strip-conv (cddr p)))))))

		# our proofs against an MMU file's, its sharing expanded: (equal-with-conversions
		# equal-without differ missing examples)
		(define (compare-mmu outs mmu)
			(let ((theirs (fold
						(λ (ff x)
							(let ((x (if (and (pair? x) (memq (car x) '(local pub))) (cdr x) x)))
								(if (and (pair? x) (eq? (car x) 'theorem)) (put ff (cadr x) x) ff)))
						empty mmu)))
				(fold
					(λ (acc o)
						(lets ((same (list-ref acc 0)) (eq (list-ref acc 1)) (df (list-ref acc 2)) (missing (list-ref acc 3)) (ex (list-ref acc 4))
								(name (car o)) (t (get theirs name #f)) (theirs (and t (unshare (list-ref t 6))))
								(ours (and (not (error? (cadr o))) (caddr (cadr o)))))
							(cond
								((error? (cadr o)) acc)
								((not t) (list same eq df (+ missing 1) ex))
								((equal? (strip-conv ours) (strip-conv theirs))
									(list (if (equal? ours theirs) (+ same 1) same) (+ eq 1) df missing ex))
								(else (list same eq (+ df 1) missing (if (< (length ex) 5) (append ex (list (list name (strip-conv ours) (strip-conv theirs)))) ex))))))
					(list 0 0 0 0 '()) outs)))

		# --Units in parallel (PA6). A unit the cache does not have is elaborated in a job of (ya par)
		# against the steps of its imports, as a unit importing cache hits is, when it can be: its
		# declarations after its imports, none frozen, the units of its closure such units or hits, no
		# error, its MM1 Lisp world unchanged. The run takes the unit as a cached one, its pieces,
		# outcomes and cache entry those of the job; it elaborates any other unit, as with 1 job

		# the units of decls in the order they are entered: an ff of index → (NAME KEY ITEMS), ITEMS
		# its own items and (imp INDEX MERGE) for each merge, the units entered inside it left out
		(define (unit-table decls)
			(let loop ((ds decls) (stack '()) (n 0) (table empty) (index empty))
				(if (null? ds)
					(ff-map (λ (i u) (list (car u) (cadr u) (reverse (caddr u)))) table)
					(lets ((x (car ds))
							(add (λ (y) (if (null? stack) table (let ((u (get table (car stack) #f))) (put table (car stack) (list (car u) (cadr u) (cons y (caddr u)))))))))
						(case (car x)
							((enter) (loop (cdr ds) (cons n stack) (+ n 1) (put table n (list (cadr x) (list-ref x 4) '())) (put index (cadr x) n)))
							((leave) (loop (cdr ds) (cdr stack) n table index))
							((merge) (loop (cdr ds) stack n (add (list 'imp (get index (cadr x) #f) x)) index))
							(else (loop (cdr ds) stack n (add x) index)))))))

		(define (own-items u) (filter (λ (x) (not (memq (car x) '(imp option)))) (caddr u)))

		# a unit whose declarations are 1 cache entry, read
		(define (unit-hit? u)
			(let ((o (own-items u)))
				(and (pair? o) (null? (cdr o)) (eq? (car (car o)) 'cached) (pair? (list-ref (car o) 4)) (not (error? (list-ref (car o) 4))))))

		(define (unit-eligible? u)
			(and (not (any (λ (x) (memq (car x) '(frozen closure cached par))) (own-items u)))
				(let after ((xs (caddr u)) (own #f))
					(cond
						((null? xs) #t)
						((eq? (car (car xs)) 'imp) (and (not own) (after (cdr xs) own)))
						(else (after (cdr xs) (or own (not (eq? (car (car xs)) 'option)))))))))

		(define (unit-imports u) (map cadr (filter (λ (x) (eq? (car x) 'imp)) (caddr u))))

		# the items a job of unit u runs: the units of its closure, entered as the run enters them, each
		# but u and hits with its own items replaced by its steps in ifaces ((INDEX . STEPS) ...); u
		# keyed by key
		(define (job-decls table u key ifaces)
			(define (emit v seen out)
				(lets ((x (get table v #f)) (name (car x)) (hit (unit-hit? x)))
					(let loop ((items (caddr x)) (seen (put seen v #t)) (out (cons (list 'enter name #f "" (if (eq? v u) key (cadr x))) out)) (placed #f))
						(cond
							((null? items) (values seen (cons (list 'leave name #f "" #f) out)))
							((eq? (car (car items)) 'imp)
								(lets ((j (cadr (car items)))
										(seen out (if (get seen j #f) (values seen out) (emit j seen out))))
									(loop (cdr items) seen (cons (caddr (car items)) out) placed)))
							((or (eq? v u) hit (eq? (car (car items)) 'option)) (loop (cdr items) seen (cons (car items) out) placed))
							(placed (loop (cdr items) seen out placed))
							(else (loop (cdr items) seen (cons (list 'par name #f "" (list '() (cdr (assq v ifaces)) '() 0 #f)) out) #t))))))
			(lets ((seen out (emit u empty '()))) (reverse out)))

		(define (bad-outcome? o) (or (error? o) (error? (cadr o))))

		# a job: unit i elaborated on the results of the jobs it depends on, rs. → #false, or
		# (IFACES PIECES OUTS SHARED), IFACES the steps of the job units of its closure and its own
		(define (unit-job run S table i rs)
			(if (any not rs)
				#f
				(lets ((ifaces (fold (λ (acc r) (fold (λ (acc p) (if (assq (car p) acc) acc (cons p acc))) acc (car r))) '() rs))
						(u (get table i #f))
						(key (or (cadr u) "par")))
					(if (null? (own-items u))
						(list (cons (cons i '()) ifaces) '() '() 0)
						(lets ((outs pubs prof (run-decls run S (job-decls table i key ifaces)))
								(r (if (any bad-outcome? outs) "" (entries-pieces run pubs outs)))
								(entry (and (pair? r) (get (cadddr r) key #f))))
							(and entry
								(list (cons (cons i (reverse (cadr entry))) ifaces) (reverse (car entry)) outs (caddr r))))))))

		# Replace each clean unit with its result; workers see import interfaces, never the cache.
		(define (par-decls sys run S decls)
			(lets ((original (unit-table decls))
					(cache (and (opt run 'cache) (make-cache (sys-fs sys) (opt run 'cache))))
					(options (map (λ (k) (opt run k)) '(build store fuel param format)))
					(keys (if cache (unit-keys (sys-fs sys) (opt run 'base) original unit-imports options) empty))
					(replayable (letrec ((visit (λ (seen i)
						(if (get seen i #f) seen
							(lets ((u (get original i #f)) (ds (unit-imports u)) (seen (fold visit seen ds)))
								(put seen i (if (and (unit-eligible? u) (not (any (λ (x) (eq? (car x) 'lisp)) (own-items u)))
									(all (λ (j) (eq? (get seen j #f) 'yes)) ds)) 'yes 'no)))))))
						(ff-fold (λ (seen i _) (visit seen i)) empty keys)))
					(hits (ff-fold (λ (ff i key)
						(let ((v (and (eq? (get replayable i #f) 'yes) (string? key) (read-entry cache key))))
							(if (unit-entry? run v) (put ff i v) ff))) empty keys))
					(table (ff-map (λ (i u)
						(let ((r (get hits i #f)))
							(list (car u) #f (if r
								(append (filter (λ (x) (memq (car x) '(imp option))) (caddr u))
									(list (list 'cached (car u) #f "" (cons '() (cdr r)))))
								(caddr u))))) original))
					(n (ff-fold (λ (n i u) (+ n 1)) 0 table))
					(is (iota 0 1 n))
					(hit (fold (λ (ff i) (put ff i (unit-hit? (get table i #f)))) empty is))
					(ok (fold (λ (ff i) (put ff i (or (get hit i #f) (unit-eligible? (get table i #f))))) empty is))
					# index → the indices of its closure, as an ff
					(closure
						(fold
							(λ (memo i)
								(let visit ((i i) (memo memo))
									(if (get memo i #f)
										memo
										(let ((memo (fold (λ (memo j) (visit j memo)) memo (unit-imports (get table i #f)))))
											(put memo i
												(fold (λ (c j) (ff-fold (λ (c k v) (put c k #t)) (put c j #t) (get memo j empty))) empty (unit-imports (get table i #f))))))))
							empty is))
					(job (fold (λ (ff i) (put ff i (and (not (get hit i #f)) (get ok i #f) (ff-fold (λ (a k v) (and a (get ok k #f))) #t (get closure i empty))))) empty is))
					# the nearest job units i depends on, through hits
					(deps (λ (i)
						(let loop ((js (unit-imports (get table i #f))) (seen empty) (out '()))
							(cond
								((null? js) (reverse out))
								((get seen (car js) #f) (loop (cdr js) seen out))
								((get job (car js) #f) (loop (cdr js) (put seen (car js) #t) (cons (car js) out)))
								(else (loop (append (unit-imports (get table (car js) #f)) (cdr js)) (put seen (car js) #t) out))))))
					(js (filter (λ (i) (get job i #f)) is))
					(jrun (fold del run '(fs clock t0 decls mm0-flat mm0-loaded mm0-decls)))
					(rs (if (null? js) '() (par-dag (λ (i rs) (unit-job jrun S table i rs)) (map (λ (i) (cons i (deps i))) js))))
					(done (fold (λ (ff ir)
						(lets ((i (car ir)) (r (cdr ir)))
							(if (not r) ff
								(lets ((steps (cdr (assq i (car r)))) (key (get keys i #f)))
									(if (and (eq? (get replayable i #f) 'yes) (string? key)) (write-entry cache key (cons (cadr r) steps)))
									(put ff i (list 'par (car (get table i #f)) #f "" (list (cadr r) steps (caddr r) (cadddr r))))))))
						(ff-map (λ (i v) (list 'cached (car (get table i #f)) #f "" v)) hits) (zip cons js rs))))
				(if (opt run 'cache-trace)
					(ff-fold (λ (_ i key) (write-stdout sys (msg "cache-unit " (car (get original i #f)) " " key " " (if (get hits i #f) "hit" "miss") "\n"))) #t keys))
				(if cache (let ((nh (length (ff->list hits)))) (write-stdout sys (msg "cache: " nh " hits, " (- n nh) " misses\n"))))
				(let loop ((ds decls) (stack '()) (k 0) (placed empty) (out '()))
					(if (null? ds) (reverse out)
						(lets ((x (car ds)) (i (and (pair? stack) (car stack))) (r (and i (get done i #f))))
							(case (car x)
								((enter) (loop (cdr ds) (cons k stack) (+ k 1) placed (cons (list 'enter (cadr x) #f "" #f) out)))
								((leave) (loop (cdr ds) (cdr stack) k placed (cons x out)))
								((merge option) (loop (cdr ds) stack k placed (cons x out)))
								(else (cond
									((not r) (loop (cdr ds) stack k placed (cons x out)))
									((get placed i #f) (loop (cdr ds) stack k placed out))
									(else (loop (cdr ds) stack k (put placed i #t) (cons r out)))))))))))

		(define (say sys . parts) (write-stdout sys (string-append (msg* parts) "\n")))

		(define (print-error sys run e)
			(say sys (if (eq? (opt run 'errors) 'sexp) (error-sexp e) (error-line e)))
			(let ((x (opt run 'expand)))
				(if x
					(let ((full (error-get e (car x))))
						(if full
							(say sys "  " (symbol->string (cadr x)) "@" (show-path (caddr x)) " = " (sexp-text (expand-handle full (caddr x)))))))))

		# --expand FIELD@PATH: (TERM-FIELD FIELD PATH)
		(define (parse-handle s)
			(let ((parts (split-char s #\@)))
				(and (= (length parts) 2)
					(let ((field (string->symbol (car parts)))
							(path (if (equal? (cadr parts) "root") '() (map (λ (w) (string->number w 10)) (split-char (cadr parts) #\.)))))
						(and (all number? path) (memq field '(expected actual))
							(list (if (eq? field 'expected) 'expected-term 'actual-term) field path))))))

		(define usage "usage: ya-lisp PROOF-FILE check [--only NAME [--repeat N]] [--store c|ref] [--errors line|sexp] [--fuel N] [--steps] [--profile] [--emit FILE] [--out FILE.mmu | --out FILE.mmb [--strip]] [--cache DIR] [--mmu FILE] [--variants FILE] [--expand FIELD@PATH] [--param STRING] [--negative-control FILE.mmu]")

		# run with its format, that of --out's file, MMB when there is none; or a message
		(define (with-format run)
			(lets ((out (opt run 'out)) (mmb? (and out (string-suffix? ".mmb" out))))
				(cond
					((and (opt run 'strip) (not mmb?)) "--strip is for --out FILE.mmb")
					((and (opt run 'control) mmb?) "--negative-control writes MMU only, not --out FILE.mmb")
					(else (put run 'format (if (or mmb? (not out)) 'mmb 'mmu))))))

		# command line → run ff, or a message
		(define (parse-args args)
			(if (not (and (pair? args) (equal? (car args) "check")))
				usage
				(let loop ((as (cdr args)) (run (list->ff (list (cons 'store 'c) (cons 'errors 'line)))))
					(cond
						((null? as) (with-format run))
						((equal? (car as) "--cache-trace") (loop (cdr as) (put run 'cache-trace #t)))
						((equal? (car as) "--strip") (loop (cdr as) (put run 'strip #t)))
						((equal? (car as) "--steps") (loop (cdr as) (put run 'steps #t)))
						((equal? (car as) "--profile") (loop (cdr as) (put run 'profile #t)))
						((null? (cdr as)) usage)
						(else
							(let ((k (car as)) (v (cadr as)) (more (cddr as)))
								(cond
									((equal? k "--only") (loop more (put run 'only (string->symbol v))))
									((equal? k "--store") (if (member v '("c" "ref")) (loop more (put run 'store (string->symbol v))) usage))
									((equal? k "--errors") (if (member v '("line" "sexp")) (loop more (put run 'errors (string->symbol v))) usage))
									((equal? k "--fuel") (let ((n (string->number v 10))) (if (and n (>= n 0)) (loop more (put run 'fuel n)) usage)))
									((equal? k "--repeat") (let ((n (string->number v 10))) (if (and n (>= n 0)) (loop more (put run 'repeat n)) usage)))
									((equal? k "--emit") (loop more (put run 'emit v)))
									((equal? k "--out") (loop more (put run 'out v)))
									((equal? k "--base") (loop more (put run 'base v)))
									((equal? k "--cache") (loop more (put run 'cache v)))
									((equal? k "--mmu") (loop more (put run 'mmu v)))
									((equal? k "--variants") (loop more (put run 'variants v)))
									((equal? k "--param") (loop more (put run 'param v)))
									((equal? k "--negative-control") (loop more (put run 'control v)))
									((equal? k "--expand") (let ((h (parse-handle v))) (if h (loop more (put run 'expand h)) usage)))
									(else usage))))))))

		(define (read-sexps fs path)
			(let ((text (read-file-string fs path)))
				(and text (force-ll (read-ll text)))))

		(define (clock-of run) (let ((c (opt run 'clock))) (and c (c))))

		(define (ms us) (quotient (+ us 500) 1000))

		# the n largest of an ff of times, as (KEY . TIME), largest first
		(define (largest ff n)
			(define (insert x xs)
				(cond
					((null? xs) (list x))
					((> (cdr x) (cdr (car xs))) (cons x xs))
					(else (cons (car xs) (insert x (cdr xs))))))
			(ff-fold (λ (top k t) (let ((xs (insert (cons k t) top))) (if (> (length xs) n) (take xs n) xs))) '() ff))

		(define (unit-task u)
			(let ((parts (split-char (symbol->string u) #\/)))
				(string->symbol (if (null? (cdr parts)) (symbol->string u) (car parts)))))

		# --profile: where the time of the run went, in ms
		(define (print-profile sys run prof t1 t2 t3)
			(lets ((kinds (caddr prof)) (units (cadddr prof)) (thms (list-ref prof 4))
					(tasks (ff-fold (λ (ff u t) (let ((k (unit-task u))) (put ff k (+ t (get ff k 0))))) empty units)))
				(say sys "profile: " (ms (- t1 (opt run 't0))) " ms from main to the declarations (the .mm0 read, units flattened), "
					(ms (- t2 t1)) " ms the declarations, " (ms (- t3 t2)) " ms output and checks after them")
				(for-each (λ (x) (say sys "profile: kind " (car x) " " (ms (cdr x)) " ms")) (largest kinds 20))
				(for-each (λ (x) (say sys "profile: task " (car x) " " (ms (cdr x)) " ms")) (largest tasks 30))
				(for-each (λ (x) (say sys "profile: unit " (car x) " " (ms (cdr x)) " ms")) (largest units 15))
				(for-each (λ (x) (say sys "profile: theorem " (car x) " " (ms (cdr x)) " ms")) (largest thms 15))))

		# elaborate per run; → exit status
		(define (check-file sys f run)
			(lets ((fs (sys-fs sys))
					(S (if (eq? (opt run 'store) 'c) c-store reference-store))
					(mm0-path (opt run 'mm0-path))
					(loaded (opt run 'mm0-loaded))
					(t1 (clock-of run))
					# with more than 1 job, units elaborated in jobs first (par-decls)
					(decls
						(if (and (or (opt run 'cache) (> (par-jobs sys) 1)) (not (opt run 'only)))
							(par-decls sys run S (opt run 'decls))
							(opt run 'decls)))
					(outs pubs prof (run-decls run S decls))
					(t2 (clock-of run)))
				(define (bad? o) (or (error? o) (error? (cadr o))))
				# an output not written leaves no older file at its path (E8.6 review 7)
				(define (refuse path . parts) (delete-file fs path) (say sys (msg* parts)))
				# nor one written in part
				(define (unwritten what path) (refuse path what ": cannot write " path))
				(define (out-error o) (if (error? o) o (cadr o)))
				(lets ((mm0-errors proved
							(cond
								((opt run 'only) (values '() #f))
								((mm0-error? loaded) (values (list (make-error 'io (format-error loaded) 'file (opt run 'file))) 0))
								((not (eq? loaded #t)) (values (list (make-error 'io (msg "cannot read " mm0-path) 'file (opt run 'file))) 0))
								(else (compare-mm0 run pubs (opt run 'mm0-flat) (fold (λ (ff o) (if (and (not (error? o)) (error? (cadr o))) (put ff (car o) #t) ff)) empty outs)))))
						(errors (append (map out-error (filter bad? outs)) mm0-errors))
						(done (filter (λ (o) (not (bad? o))) outs)))
					(for-each (λ (e) (print-error sys run e)) errors)
					# a later theorem may use a failed one, so a partial file would be wrong
					(define emitted
						(let ((path (opt run 'emit)))
							(cond
								((not path) #t)
								((pair? errors) (refuse path "emit: " path " not written, " (length errors) " errors") #f)
								((write-file-string fs path
										(string-concatenate (map (λ (o) (string-append (mmu-line (list-ref o 4) (if (list-ref o 3) 'pub 'local) (cadr o)) "\n")) done)))
									#t)
								(else (unwritten "emit" path) #f))))
					(define written
						(let ((path (opt run 'out)))
							(cond
								((not path) #t)
								# a negative control only: the output whatever failed, so that mm0-rs and mm0-c judge it
								((opt run 'control)
									(lets ((bvs (read-file-chunks fs (opt run 'control)))
											(items atoms (if bvs (mmu-read-chunks bvs empty-atoms) (values "cannot read it" empty-atoms))))
										(if (string? items)
											(begin (refuse path "out: " path " not written: " (opt run 'control) ": " items) #f)
											(lets ((theirs (fold (λ (ff x) (if (eq? (item-kind x) 'theorem) (put ff (item-name x) x) ff)) empty items))
													(subst (filter (λ (x) x) (map (λ (o) (let ((x (and (not (error? o)) (error? (cadr o)) (get theirs (car o) #f))))
																(and x (list (car o) (list ':raw x) 0 (list-ref o 3) (list-ref o 4)))))
															outs)))
													(r (output run pubs (append done subst))))
												(cond
													((string? r) (refuse path "out: " path " not written: " r) #f)
													((write-file fs path (car r))
														(say sys "out: " path ": a negative control, " (length subst) " failed theorems with the proofs of " (opt run 'control)) #f)
													(else (unwritten "out" path) #f))))))
								((pair? errors) (refuse path "out: " path " not written, " (length errors) " errors") #f)
								((opt run 'only) (refuse path "out: " path " not written: --only elaborates 1 theorem") #f)
								(else
									(let ((r (output run pubs done)))
										(cond
											((string? r) (refuse path "out: " path " not written: " r) #f)
											((write-file fs path (car r))
												(say sys "out: " path ": " (cadr r) " declarations, " (fold + 0 (map bytevector-length (car r))) " bytes, "
													(caddr r) " shared subproofs")
												#t)
											(else (unwritten "out" path) #f)))))))
					(say sys (opt run 'file) ": " (length done) " theorems elaborated and replay-checked, " (length errors) " errors"
						(let ((n (length (filter (λ (e) (and (eq? (cadddr e) 'cached) (eq? (decl-kind (cadr e)) 'theorem))) pubs))))
							(if (> n 0) (msg ", " n " theorems from the cache") ""))
						(if proved (msg "; proves the first " proved " of " (length (filter logical? (opt run 'mm0-flat))) " declarations of " (get f 'mm0 #f)) "")
						"; " (fold (λ (n o) (+ n (if (error? o) 0 (caddr o)))) 0 outs) " unification steps")
					(if (opt run 'steps)
						(for-each (λ (o) (if (not (error? o)) (say sys "steps " (car o) " " (caddr o)))) outs))
					(if (opt run 'mmu)
						(let ((mmu (read-sexps fs (opt run 'mmu))))
							(if (not mmu)
								(say sys "mmu: cannot read " (opt run 'mmu))
								(lets ((r (compare-mmu outs mmu)) (same (list-ref r 0))
										(eq (list-ref r 1)) (df (list-ref r 2)) (missing (list-ref r 3)) (ex (list-ref r 4)))
									(say sys "mmu: " (length done) " theorems: " eq " equal to " (opt run 'mmu) " with conversions dropped and sharing expanded, "
										same " of them with the same conversions, " df " differ, " missing " not there")
									(for-each (λ (x) (say sys "mmu: " (car x) " here " (sexp-text (cadr x)) "\nmmu: " (car x) " there " (sexp-text (caddr x)))) ex)))))
					(if prof (print-profile sys run prof t1 t2 (clock-of run)))
					(if (and (null? errors) emitted written) 0 1))))

		# a theorem form's binders, for a variant that changes its statement
		(define (theorem-binders decls name)
			(let ((d (find (λ (d) (and (eq? (car d) 'theorem) (eq? (cadr d) name))) decls)))
				(and d (cdr (list-ref d 4)))))

		# --variants FILE: each (variant ID (theorem NAME) OPTION ... (expect KIND PATH)) runs NAME
		# alone with the options (proof PRE) (statement STRING) (fuel N) (sealed DEF ...)
		# (extra-args #false), and must fail with KIND at PATH
		(define (check-variants sys f run)
			(let ((vs (read-sexps (sys-fs sys) (opt run 'variants))))
				(if (not vs)
					(begin (say sys "variants: cannot read " (opt run 'variants)) 1)
					(let loop ((vs vs) (bad 0) (n 0))
						(if (null? vs)
							(begin (say sys "variants: " n " broken proofs, " bad " not rejected as expected") (if (= bad 0) 0 1))
							(let* ((v (car vs)) (id (cadr v)) (o (λ (k) (let ((x (assq k (cddr v)))) (and x (cdr x)))))
									(name (car (o 'theorem)))
									(decl (find (λ (d) (eq? (cadr d) name)) (opt run 'decls)))
									(binders (and decl (theorem-binders (opt run 'decls) name)))
									(run (pipe run
											(put 'only name)
											(put 'proof (o 'proof))
											(put 'statement (and (o 'statement) (car (o 'statement))))
											(put 'binders binders)
											(put 'fuel (if (o 'fuel) (car (o 'fuel)) (opt run 'fuel)))
											(put 'sealed (o 'sealed))
											(put 'no-extra-args (and (o 'extra-args) (not (car (o 'extra-args)))))))
									(S (if (eq? (opt run 'store) 'c) c-store reference-store)))
								(lets ((outs pubs prof (run-decls run S (opt run 'decls)))
										(e (and (pair? outs) (let ((o (last outs #f))) (if (error? o) o (and (error? (cadr o)) (cadr o))))))
										(expect (o 'expect))
										(good (and e (eq? (error-kind e) (car expect)) (equal? (error-get e 'path) (cadr expect)))))
									(say sys "variant " id ": " (if good "rejected as expected" "NOT AS EXPECTED"))
									(if e (print-error sys run e) (say sys "accepted"))
									(loop (cdr vs) (if good bad (+ bad 1)) (+ n 1)))))))))

		# (define main (proof-main F))
		(define (proof-main f)
			(λ (sys)
				(lets ((t0 (sys-clock sys)) (cl (command-line sys)) (run (parse-args (cdr cl))))
					(if (string? run)
						(begin (write-stderr sys (string-append run "\n")) 2)
						(lets ((file (car cl))
								(text (or (read-file-string (sys-fs sys) file) ""))
								(run (put run 'base (or (opt run 'base) (directory-of file))))
								(mm0-path (normalize-path (string-append (opt run 'base) "/" (get f 'mm0 #f))))
								(memo (and (not (opt run 'only)) (not (opt run 'variants)) (not (opt run 'control)) (not (opt run 'emit)) (not (opt run 'mmu)) (opt run 'cache)))
								(build (and memo (assq proof-file (sys-export-keys sys 'proof-file))))
								(native (and build (eq? (opt run 'store) 'c) (read-file-chunks (sys-fs sys) "/proc/self/exe")))
								(run (pipe run (put 'cache (and build (or native (not (eq? (opt run 'store) 'c))) memo))
									(put 'build (and build (list (cdr build) (and native (blake3 native)))))))
								(flat loaded (load-mm0 (sys-fs sys) (opt run 'cache) (opt run 'build) mm0-path))
								(decls origin (file-decls f (if memo (list->ff (sys-export-keys sys 'F)) empty)))
								(run (pipe run
										(put 'fs (sys-fs sys))
										(put 't0 t0)
										(put 'clock (and (opt run 'profile) (λ () (sys-clock sys))))
										(put 'decls decls)
										(put 'origin origin)
										(put 'file file)
										(put 'mm0-path mm0-path)
										(put 'mm0-loaded loaded)
										(put 'mm0-flat flat)
										(put 'mm0-decls
											(fold (λ (ff d) (if (and (logical? d) (decl-name d)) (put ff (decl-name d) d) ff)) empty flat))
										(put 'lines (form-lines text)))))
							(let ((status (if (opt run 'variants) (check-variants sys f run) (check-file sys f run))))
								(if memo (cache-sweep (make-cache (sys-fs sys) memo) '(("elab" "unit") ("mm0") ("elab" "imports")) "YA_ELAB_CACHE_MIB"))
								status))))))))
