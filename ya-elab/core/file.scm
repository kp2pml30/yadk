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
#   (define main (proof-main F))
# A binder group is (x ... SORT), (x ... (SORT DEP ...)), (bound x ... SORT) or a hypothesis
# (NAME #"FORMULA"), _ for no name. Each form becomes the MM0 statement it stands for, parsed and
# checked by (mm0 parse) against the environment so far. A proof is a refine pre-expression or a
# tactic, a procedure from a state to a result (core tactic).
# proof-main checks the public declarations against the .mm0's, in order: a proof file may prove a
# prefix of it. --only NAME elaborates NAME in its context without the declarations after it or the
# .mm0 comparison: a fast loop, not a verdict. The .mm0 and nothing else is read: the program gets sys from main and passes its fs
# to the loader (ED2 revised, LD1)

(define-library (core file)
	(import (owl toplevel) (owl sexp) (ya store) (ya store reference)
		(mm0 error) (mm0 lex) (mm0 env) (mm0 parse) (mm0 load)
		(core error) (core context) (core conv) (core tactic) (core replay))
	(export
		proof-file sort term def axiom theorem delimiter prefix infixl infixr coercion set-option
		proof-main
		refine by focus have get-goals traced tac-then tac-orelse tac-bind tac-return tac-fail)
	(begin
		(define (msg* parts)
			(fold (λ (acc x) (string-append acc (if (string? x) x (list->string (render x '()))))) "" parts))

		(define (msg . parts) (msg* parts))

		(define (join sep xs)
			(if (null? xs) "" (fold (λ (acc x) (string-append acc sep x)) (car xs) (cdr xs))))

		# --The file value

		# decls, newest first: (KIND NAME VISIBILITY TEXT PROOF), TEXT the MM0 statement or ! and an
		# error; PROOF of a theorem is (PROOF . BINDER-FORMS)
		(define (proof-file mm0)
			(list->ff (list (cons 'mm0 mm0) (cons 'decls '()) (cons 'options empty))))

		(define (add-decl f kind name vis text proof)
			(put f 'decls (cons (list kind name vis text proof) (get f 'decls '()))))

		(define (option-set f key value)
			(put f 'options (put (get f 'options empty) key value)))

		(define-syntax set-option
			(syntax-rules ()
				((set-option f key value) (define f (option-set f 'key value)))))

		(define (word x) (if (string? x) x (list->string (render x '()))))

		(define (string-prefix? p s) (and (>= (string-length s) (string-length p)) (equal? (substring s 0 (string-length p)) p)))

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

		(define (delimiter-text left right)
			(statement "delimiter" (string-append "$ " left " $") (if right (string-append "$ " right " $") "")))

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

		(define (decl-error run kind name message . fields)
			(make-error* kind message (append (list 'file (opt run 'file) 'line (get (opt run 'lines) name #f) 'decl name) fields)))

		# the outcome of elaborating 1 theorem: (values proof-or-error steps st)
		(define (elaborate run S st ctx d proof)
			(lets ((name (decl-name d)) (args (list-ref d 2)) (hyps (list-ref d 3)) (concl (list-ref d 4))
					(mark st ((store-checkpoint S) st))
					(st ((store-set-fuel S) st (opt run 'fuel)))
					(s (start-state S st ctx name (opt run 'file) (get (opt run 'lines) name #f) args hyps concl (opt run 'extra-args)))
					(steps0 (state-get s 'steps0))
					(tac (if (procedure? proof) proof (refine proof)))
					(r ((traced (list 'theorem name) tac) s))
					(r (if (result-ok? r) (extract (result-state r)) r))
					(st (state-get (result-state r) 'st))
					(steps (- (car ((store-stats S) st)) steps0))
					(st ((store-rollback S) st mark)))
				(if (not (result-ok? r))
					(values (result-value r) steps st)
					(let ((check (replay ctx args hyps concl (result-value r))))
						(values
							(if (eq? check #t)
								(result-value r)
								(decl-error run 'replay name (string-append "the checker rejects the proof: " check)))
							steps st)))))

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

		# run every declaration in order: (values outcomes publics) where outcomes are
		# (NAME proof-or-error steps) for elaborated theorems and errors of other declarations
		(define (run-decls run S decls)
			(let loop ((ds decls) (ctx ctx-empty) (st ((store-start S))) (outs '()) (pubs '()))
				(if (null? ds)
					(values (reverse outs) (reverse pubs))
					(lets ((item (car ds)) (kind (car item)) (name (cadr item)) (vis (caddr item)) (text (cadddr item))
							(proof (list-ref item 4))
							(only (opt run 'only))
							(text (if (and (eq? name only) (opt run 'statement) (eq? kind 'theorem))
									(assert-text "theorem" name (opt run 'binders) (opt run 'statement))
									text)))
						(define (stop e) (values (reverse (cons e outs)) (reverse pubs)))
						(define (next ctx st outs pubs) (if (eq? name only) (values (reverse outs) (reverse pubs)) (loop (cdr ds) ctx st outs pubs)))
						(cond
							((string-prefix? "!" text)
								(stop (decl-error run 'syntax name (substring text 1 (string-length text)))))
							((not (memq vis (case kind ((def) '(pub local abstract)) ((theorem) '(pub local)) (else '(pub)))))
								(stop (decl-error run 'syntax name (msg "a " kind " cannot be " vis))))
							(else
							(let* ((env (ctx-get ctx 'env)) (d (parse-text env text)))
								(if (fault? d)
									(stop (decl-error run 'statement name (msg (fault-kind d) ": " (fault-message d) ": " text)))
									(let ((env2 (env-add env d)))
										(if (fault? env2)
											(stop (decl-error run 'statement name (msg (fault-kind env2) ": " (fault-message env2))))
											(lets ((ctx (ctx-put ctx 'env env2)) (pubs (let ((p (public d vis))) (if p (cons p pubs) pubs))))
												(case kind
													((term) (loop (cdr ds) (ctx-add-head ctx name) st outs pubs))
													((def)
														(lets ((args (list-ref d 2)) (value (list-ref d 5)) (ctx (ctx-add-head ctx name))
																(sealed (memq name (or (opt run 'sealed) '()))))
															(cond
																((pair? (list-ref d 4))
																	(stop (decl-error run 'syntax name "definitions with dummy variables are not supported yet")))
																((or (not value) sealed) (loop (cdr ds) (ctx-add-def ctx name (list args #f)) st outs pubs))
																(else
																	(lets ((vars st (binder-vars S st args (store-formal S)))
																			(body st (build S st ctx value vars))
																			(st ((store-define S) st (ctx-head ctx name) body)))
																		(loop (cdr ds) (ctx-add-def ctx name (list args value)) st outs pubs))))))
													((axiom)
														(lets ((info st (thm-info S st ctx d))) (loop (cdr ds) (ctx-add-thm ctx name info) st outs pubs)))
													((theorem)
														(cond
															((and only (not (eq? name only)))
																(lets ((info st (thm-info S st ctx d))) (loop (cdr ds) (ctx-add-thm ctx name info) st outs pubs)))
															((let ((theirs (get (opt run 'mm0-decls) name #f)) (ours (public d vis)))
																	(and only ours theirs (not (equal? ours theirs))))
																(stop (decl-error run 'statement name "differs from the .mm0's statement")))
															(else
															(lets ((proof (if (and (eq? name only) (opt run 'proof)) (car (opt run 'proof)) (car proof)))
																	# --repeat N: N more times first, for timing
																	(st (let again ((k (or (opt run 'repeat) 0)) (st st))
																			(if (= k 0) st (lets ((o n st (elaborate run S st ctx d proof))) (again (- k 1) st)))))
																	(out steps st (elaborate run S st ctx d proof))
																	(info st (thm-info S st ctx d)))
																(next (ctx-add-thm ctx name info) st (cons (list name out steps (public d vis) d) outs) pubs)))))
													(else (loop (cdr ds) ctx st outs pubs))))))))))))))

		# publics against the .mm0's declarations without delimiters: errors, and the count proved
		(define (compare-mm0 run publics theirs)
			(let loop ((ours (filter (λ (d) (not (eq? (decl-kind d) 'delimiter))) publics))
					(theirs (filter (λ (d) (not (memq (decl-kind d) '(delimiter import)))) theirs))
					(n 0))
				(cond
					((null? ours) (values '() n))
					((null? theirs)
						(values (list (decl-error run 'statement (decl-name (car ours)) "a public declaration the .mm0 does not have")) n))
					((equal? (car ours) (car theirs)) (loop (cdr ours) (cdr theirs) (+ n 1)))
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
					(list (decl-name d) (binders-sexp (list-ref d 2)) (list-ref d 3) (list-ref d 4) '() proof))))

		# p with MMU's (:let H P BODY) sharing expanded
		(define (unshare p)
			(let walk ((p p) (lets empty))
				(cond
					((symbol? p) (get lets p p))
					((not (pair? p)) p)
					((eq? (car p) ':let) (walk (cadddr p) (put lets (cadr p) (walk (caddr p) lets))))
					((eq? (car p) ':conv) (list ':conv (cadr p) (caddr p) (walk (cadddr p) lets)))
					(else (cons (car p) (cons (cadr p) (map (λ (q) (walk q lets)) (cddr p))))))))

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
								(name (car o)) (t (get theirs name #f)) (theirs (and t (unshare (list-ref t 6)))))
							(cond
								((error? (cadr o)) acc)
								((not t) (list same eq df (+ missing 1) ex))
								((equal? (strip-conv (cadr o)) (strip-conv theirs))
									(list (if (equal? (cadr o) theirs) (+ same 1) same) (+ eq 1) df missing ex))
								(else (list same eq (+ df 1) missing (if (< (length ex) 5) (append ex (list (list name (strip-conv (cadr o)) (strip-conv theirs)))) ex))))))
					(list 0 0 0 0 '()) outs)))

		(define (say sys . parts) (write-stdout sys (string-append (msg* parts) "\n")))

		(define (print-error sys run e)
			(say sys (if (eq? (opt run 'errors) 'sexp) (error-sexp e) (error-line e)))
			(let ((x (opt run 'expand)))
				(if x
					(let ((full (error-get e (car x))))
						(if full
							(say sys "  " (symbol->string (cadr x)) "@" (show-path (caddr x)) " = " (sexp-text (expand-handle full (caddr x)))))))))

		(define (split-char s c)
			(let loop ((cs (string->list s)) (cur '()) (out '()))
				(cond
					((null? cs) (reverse (cons (list->string (reverse cur)) out)))
					((eq? (car cs) c) (loop (cdr cs) '() (cons (list->string (reverse cur)) out)))
					(else (loop (cdr cs) (cons (car cs) cur) out)))))

		# --expand FIELD@PATH: (TERM-FIELD FIELD PATH)
		(define (parse-handle s)
			(let ((parts (split-char s #\@)))
				(and (= (length parts) 2)
					(let ((field (string->symbol (car parts)))
							(path (if (equal? (cadr parts) "root") '() (map (λ (w) (string->number w 10)) (split-char (cadr parts) #\.)))))
						(and (all number? path) (memq field '(expected actual))
							(list (if (eq? field 'expected) 'expected-term 'actual-term) field path))))))

		(define (directory-of path)
			(let ((parts (split-char path #\/)))
				(if (null? (cdr parts)) "." (join "/" (reverse (cdr (reverse parts)))))))

		# unification steps per declaration
		(define default-fuel 1000000)

		(define usage "usage: ya-lisp PROOF-FILE check [--only NAME [--repeat N]] [--store c|ref] [--errors line|sexp] [--fuel N] [--steps] [--emit FILE] [--mmu FILE] [--variants FILE] [--expand FIELD@PATH]")

		# command line → run ff, or a message
		(define (parse-args args)
			(if (not (and (pair? args) (equal? (car args) "check")))
				usage
				(let loop ((as (cdr args)) (run (list->ff (list (cons 'store 'c) (cons 'errors 'line)))))
					(cond
						((null? as) run)
						((equal? (car as) "--steps") (loop (cdr as) (put run 'steps #t)))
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
									((equal? k "--mmu") (loop more (put run 'mmu v)))
									((equal? k "--variants") (loop more (put run 'variants v)))
									((equal? k "--expand") (let ((h (parse-handle v))) (if h (loop more (put run 'expand h)) usage)))
									(else usage))))))))

		(define (read-sexps fs path)
			(let ((text (read-file-string fs path)))
				(and text (force-ll (read-ll text)))))

		# elaborate per run; → exit status
		(define (check-file sys f run)
			(lets ((fs (sys-fs sys))
					(S (if (eq? (opt run 'store) 'c) (sys-store sys) reference-store))
					(decls (reverse (get f 'decls '())))
					(mm0-path (opt run 'mm0-path))
					(loaded (opt run 'mm0-loaded))
					(outs pubs (run-decls run S decls)))
				(define (bad? o) (or (error? o) (error? (cadr o))))
				(define (out-error o) (if (error? o) o (cadr o)))
				(lets ((mm0-errors proved
							(cond
								((opt run 'only) (values '() #f))
								((mm0-error? loaded) (values (list (make-error 'io (format-error loaded) 'file (opt run 'file))) 0))
								((not (pair? loaded)) (values (list (make-error 'io (msg "cannot read " mm0-path) 'file (opt run 'file))) 0))
								(else (compare-mm0 run pubs (cdr loaded)))))
						(errors (append (map out-error (filter bad? outs)) mm0-errors))
						(done (filter (λ (o) (not (bad? o))) outs)))
					(for-each (λ (e) (print-error sys run e)) errors)
					# a later theorem may use a failed one, so a partial file would be wrong
					(if (opt run 'emit)
						(if (null? errors)
							(write-file-string fs (opt run 'emit)
								(string-concatenate (map (λ (o) (string-append (mmu-line (list-ref o 4) (if (list-ref o 3) 'pub 'local) (cadr o)) "\n")) done)))
							(say sys "emit: " (opt run 'emit) " not written, " (length errors) " errors")))
					(say sys (opt run 'file) ": " (length done) " theorems elaborated and replay-checked, " (length errors) " errors"
						(if proved (msg "; proves the first " proved " of " (length (filter (λ (d) (not (memq (decl-kind d) '(delimiter import)))) (if (pair? loaded) (cdr loaded) '()))) " declarations of " (get f 'mm0 #f)) "")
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
					(if (null? errors) 0 1))))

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
									(decl (find (λ (d) (eq? (cadr d) name)) (get f 'decls '())))
									(binders (and decl (theorem-binders (get f 'decls '()) name)))
									(run (pipe run
											(put 'only name)
											(put 'proof (o 'proof))
											(put 'statement (and (o 'statement) (car (o 'statement))))
											(put 'binders binders)
											(put 'fuel (if (o 'fuel) (car (o 'fuel)) (opt run 'fuel)))
											(put 'sealed (o 'sealed))
											(put 'extra-args (if (and (o 'extra-args) (not (car (o 'extra-args)))) #f (opt run 'extra-args)))))
									(S (if (eq? (opt run 'store) 'c) (sys-store sys) reference-store)))
								(lets ((outs pubs (run-decls run S (reverse (get f 'decls '()))))
										(e (and (pair? outs) (let ((o (last outs #f))) (if (error? o) o (and (error? (cadr o)) (cadr o))))))
										(expect (o 'expect))
										(good (and e (eq? (error-kind e) (car expect)) (equal? (error-get e 'path) (cadr expect)))))
									(say sys "variant " id ": " (if good "rejected as expected" "NOT AS EXPECTED"))
									(if e (print-error sys run e) (say sys "accepted"))
									(loop (cdr vs) (if good bad (+ bad 1)) (+ n 1)))))))))

		# (define main (proof-main F))
		(define (proof-main f)
			(λ (sys)
				(lets ((cl (command-line sys)) (run (parse-args (cdr cl))))
					(if (string? run)
						(begin (write-stderr sys (string-append run "\n")) 2)
						(lets ((file (car cl))
								(text (or (read-file-string (sys-fs sys) file) ""))
								(mm0-path (normalize-path (string-append (directory-of file) "/" (get f 'mm0 #f))))
								(loaded cache atoms (load-file (sys-fs sys) empty-cache empty-atoms mm0-path))
								(run (pipe run
										(put 'file file)
										(put 'mm0-path mm0-path)
										(put 'mm0-loaded loaded)
										(put 'mm0-decls
											(if (pair? loaded) (fold (λ (ff d) (if (decl-name d) (put ff (decl-name d) d) ff)) empty (cdr loaded)) empty))
										(put 'lines (form-lines text))
										(put 'extra-args (get (get f 'options empty) 'extra-args #f))
										(put 'fuel (or (opt run 'fuel) (get (get f 'options empty) 'fuel #f) default-fuel)))))
							(if (opt run 'variants) (check-variants sys f run) (check-file sys f run)))))))))
