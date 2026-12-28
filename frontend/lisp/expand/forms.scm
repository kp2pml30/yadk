# The forms of the prelude. An expression of the core is `(var OUT)`, `(quote DATUM)`, `(lambda PARAMETERS E)`, `(if E E E)`,
# `(letrec ((OUT LAMBDA) ...) E)`, `(seq E E)`, `(call E ...)` or `(let (OUT ...) E VALUE ...)`, whose values see none of the names OUT, as
# these are new in the scopes around it; a form makes it at once, so nothing that a program hides is in it. A constant with the word `#let` in it is
# `(quote DATUM PLACE)`, and the #f of a FORM where nothing is taken `(quote #f PLACE FORM)`
(define-library (frontend lisp expand forms)
	(import (owl toplevel) (only (frontend lisp expand read) peel place-of put-at) (frontend lisp expand scope) (frontend lisp expand rules))
	(export start scan layers)
	(begin
		(define primitives
			'(values call-with-values apply cons car cdr null? pair? eq? + - * quotient remainder = < integer? symbol? boolean? procedure? bytevector?
				list->bytevector bytevector-length bytevector-u8-ref typed? typed type-name inner error << >> band bior bxor symbol->octets octets->symbol))
		(define forms
			'(quote lambda if letrec define let let* letrec* begin cond case and or when unless case-lambda quasiquote define-record-type define-syntax
				syntax-rules do))
		(define let-word (string->symbol "#let"))
		(define core-forms
			(cons (cons let-word 'core-let) (map (lambda (s) (cons (string->symbol (str "#" s)) s)) '(quote lambda if letrec seq))))
		(define lambda-forms (list 'lambda 'case-lambda (string->symbol "#lambda")))
		# `eqv?` of the core text is its `eq?`; that of the language is in the library
		(define start
			(outermost
				(append (map (lambda (s) (list s 'prim s)) primitives)
					(append (map (lambda (s) (list s 'form s)) forms) (map (lambda (e) (list (car e) 'form (car e))) core-forms)))
				'(eqv?)))

		# -- Expressions of the core
		(define (prim name . es) (cons 'call (cons (list 'var name) es)))
		(define (quoted x) (list 'quote x))
		# the place of the first `#let` in X, or #f
		(define (let-in x place)
			(let ((place (place-of x place)) (x (peel x)))
				(if (pair? x) (or (let-in (car x) place) (let-in (cdr x) place)) (and (name? x) (eq? (spelled x) let-word) place))))
		# the datum that X writes
		(define (written x c) (let ((place (let-in x (car c)))) (if place (list 'quote (plain x) place) (quoted (plain x)))))
		(define false (quoted #f))
		# the #f that FORM gives where nothing is taken
		(define (nothing form c) (list 'quote #f (car c) form))
		(define (simple? e) (memq (car e) '(var quote)))
		# E, a var or a constant, if it is no #f, else REST
		(define (this-or e rest) (cond ((eq? (car e) 'var) (list 'if e e rest)) ((cadr e) e) (else rest)))
		(define (complaint text) (prim 'error (quoted text)))
		(define (conjunction es no) (if (null? (cdr es)) (car es) (list 'if (car es) (conjunction (cdr es) no) no)))
		(define (either es) (if (null? (cdr es)) (car es) (list 'if (car es) (quoted #t) (either (cdr es)))))
		(define (joined a b)
			(define (place e) (if (= (length e) 3) (cddr e) '()))
			(if (and (eq? (car a) 'quote) (eq? (car b) 'quote))
				(append (quoted (cons (cadr a) (cadr b))) (if (null? (place a)) (place b) (place a)))
				(prim 'cons a b)))
		# (K OUTS C') for variables of our own, which no form can name
		(define (with-own hints c k)
			(let* ((names (map (lambda (s) (make-name s 0 -1)) hints)) (d (bind-names names c))) (k (map (lambda (x) (out-name x d)) names) d)))
		# (K E' C'), where E' stands for the value of E and may be used often; HINT is a name for it
		(define (naming hint e c k)
			(if (simple? e) (k e c) (with-own (list hint) c (lambda (outs d) (list 'let outs (k (list 'var (car outs)) d) e)))))
		# the lambda whose body K makes of its parameters
		(define (procedure hints c k)
			(with-own hints c (lambda (outs d) (list 'lambda outs (k (map (lambda (o) (list 'var o)) outs))))))
		(define (appended a b c)
			(with-own '(append) c
				(lambda (outs d)
					(let ((f (list 'var (car outs))))
						(list 'letrec
							(list
								(list (car outs)
									(procedure '(l r) d
										(lambda (vs)
											(let ((l (car vs)) (r (cadr vs))) (list 'if (prim 'null? l) r (prim 'cons (prim 'car l) (list 'call f (prim 'cdr l) r))))))))
							(list 'call f a b))))))

		# -- Shapes
		# X is a list of FROM forms or more, up to TO if this is no #f
		(define (shape x from to c)
			(if (and (list? x) (<= from (length x)) (or (not to) (<= (length x) to))) x
				(wrong c (str "not the shape of " (if (and (pair? x) (name? (car x))) (spelled (peel (car x))) "a call")))))
		(define (core-shape x form c) (let ((n (case form ((if core-let) 4) ((quote) 2) (else 3)))) (shape x n n c)))
		(define (list-of x c) (let ((l (peel x))) (if (list? l) l (wrong (at x c) "not a list where one has to be"))))
		(define (clause x c) (let ((l (list-of x c))) (if (null? l) (wrong (at x c) "an empty clause") l)))
		(define (pairs l) (if (pair? l) (+ 1 (pairs (cdr l))) 0))
		# a list of `(NAME VALUE)`
		(define (bindings x c)
			(map (lambda (b) (let ((l (peel b))) (if (and (list? l) (= (length l) 2)) l (wrong (at b c) "not a name and a value where a name is bound")))) (list-of x c)))
		(define (names-of ps) (let ((ps (peel ps))) (cond ((pair? ps) (cons (car ps) (names-of (cdr ps)))) ((null? ps) '()) (else (list ps)))))
		# the names XS with the one in front of X
		(define (with-first x xs) (if (and (pair? x) (name? (car x)) (not (any (lambda (y) (same? y (peel (car x)))) xs))) (cons (peel (car x)) xs) xs))
		(define (receiver? l c) (and (pair? (cdr l)) (word? (cadr l) '=> c)))

		# a constant that E may give, as far as its forms show, or #f
		(define (constant-of e)
			(case (car e)
				((quote) e)
				((if) (or (constant-of (caddr e)) (constant-of (cadddr e))))
				((seq letrec let) (constant-of (caddr e)))
				((call) (and (eq? (car (cadr e)) 'lambda) (constant-of (caddr (cadr e)))))
				(else #f)))
		(define (small-integer? x) (and (integer? x) (<= -536870912 x) (<= x 536870911)))
		(define (by-eq? x) (or (symbol? x) (null? x) (eq? x #t) (eq? x #f) (small-integer? x)))

		# C at the place of D
		(define (placed-as d c) (context (car d) (cadr c) (cdr (cdr c))))
		# X at its place without a macro in front: `(FORM . CONTEXT)`
		(define (reveal x c)
			(let* ((c (at x c)) (x (peel x)) (m (and (pair? x) (name? (car x)) (meaning (car x) c))))
				(if (and m (eq? (car m) 'macro)) (reveal (apply-rules m x c) (used-macro c)) (cons x c))))
		# the form that X, revealed, uses
		(define (form-of x c) (let ((m (and (pair? x) (name? (car x)) (meaning (car x) c)))) (and m (eq? (car m) 'form) (cadr m))))
		(define (lambda-value? x c) (let ((r (reveal x c))) (memq (form-of (car r) (cdr r)) lambda-forms)))
		(define (variable x c)
			(let ((m (meaning x c)))
				(case (car m)
					((var prim) (list 'var (cadr m)))
					((late) (wrong c (str "used before its definition: " (spelled x))))
					((free) (wrong c (str "not bound: " (spelled x))))
					(else (wrong c (str "not a value but a form: " (spelled x)))))))

		# -- Records: a typed value over the list of the fields. The definitions `(NAME . MAKE)` that X writes
		(define (record x c)
			(define (field f)
				(let ((l (if (name? f) (list f) (peel f))) (d (at f c)))
					(cond
						((not (and (list? l) (pair? l) (name? (car l)))) (wrong d "not a field of a record"))
						((<= (length l) 2) l)
						(else (wrong d (str "nothing is mutated, so a field has no modifier: " (spelled (peel (car l)))))))))
			(define (among xs ys why) (map (lambda (x) (if (any (lambda (y) (same? x y)) ys) x (wrong c (str why (spelled x))))) xs))
			(define (constructor m)
				(if (or (not m) (name? m) (and (pair? m) (list? m) (all name? m))) m (wrong c "not a constructor of a record")))
			(let* ((x (shape x 4 #f c)) (type (plain (cadr x))) (type-name (written (cadr x) c)) (maker (constructor (peel (caddr x)))) (test (cadddr x)) (fields (map field (cdr (cdr (cdr (cdr x))))))
					(names (map (lambda (f) (peel (car f))) fields))
					(taken (if (pair? maker) (among (map peel (cdr maker)) names "the constructor takes what is no field: ") names))
					(names (among names taken "a field that the constructor does not take: ")))
				(define (is r) (list 'if (prim 'typed? r) (prim 'eq? (prim 'type-name r) type-name) false))
				(define (part l i) (if (= i 0) (prim 'car l) (part (prim 'cdr l) (- i 1))))
				(define (make c)
					(let ((d (bind-names taken c)))
						(list 'lambda (map (lambda (t) (out-name t d)) taken)
							(prim 'typed type-name (foldr (lambda (f l) (prim 'cons (list 'var (out-name f d)) l)) (quoted '()) names)))))
				(define (getter f i)
					(lambda (c)
						(procedure '(record) c
							(lambda (r) (list 'if (is (car r)) (part (prim 'inner (car r)) i) (complaint (str (plain (cadr f)) ": not a " type)))))))
				(if (not (symbol? type)) (wrong c "the name of a record type is no name"))
				(append (if maker (list (cons (if (pair? maker) (car maker) (caddr x)) make)) '())
					(append (if (peel test) (list (cons test (lambda (c) (procedure '(x) c (lambda (l) (is (car l))))))) '())
						(let loop ((fs fields) (i 0))
							(cond
								((null? fs) '())
								((null? (cdr (car fs))) (loop (cdr fs) (+ i 1)))
								(else (cons (cons (cadr (car fs)) (getter (car fs) i)) (loop (cdr fs) (+ i 1))))))))))

		# What follows calls each other, for which ya-lisp wants 1 definition
		(define knot (let ()
			(define (expand x c)
				(let* ((r (reveal x c)) (x (car r)) (c (cdr r)) (form (form-of x c)))
					(cond
						(form (let ((e (assq form core-forms))) (if e (expand-form (cdr e) (core-shape x (cdr e) c) c) (expand-form form x c))))
						((name? x) (variable x c))
						((pair? x) (cons 'call (all-of (shape x 1 #f c) c)))
						(else (quoted x)))))
			(define (all-of xs c) (map (lambda (x) (expand x c)) xs))
			(define (sequence xs c)
				(cond
					((null? xs) (wrong c "no expression where one has to be"))
					((null? (cdr xs)) (expand (car xs) c))
					(else (let ((e (expand (car xs) c))) (list 'seq e (sequence (cdr xs) c))))))

			(define (expand-form form x c)
				(case form
					((quote) (written (cadr (shape x 2 2 c)) c))
					((lambda) (let ((x (shape x 3 #f c))) (make-lambda (cadr x) (cdr (cdr x)) c)))
					((if) (let ((l (all-of (cdr (shape x 3 4 c)) c))) (list 'if (car l) (cadr l) (if (null? (cdr (cdr l))) (nothing 'if c) (caddr l)))))
					((seq) (cons 'seq (all-of (cdr x) c)))
					((begin) (sequence (cdr (shape x 2 #f c)) c))
					((let)
						(let ((x (shape x 3 #f c)))
							(if (name? (cadr x)) (named-let (cadr x) (bindings (caddr (shape x 4 #f c)) c) (cdr (cdr (cdr x))) c)
								(let ((bs (bindings (cadr x) c))) (cons 'let (append (cdr (make-lambda (map car bs) (cdr (cdr x)) c)) (all-of (map cadr bs) c)))))))
					((core-let)
						(let* ((e (expand (caddr x) c)) (d (bind-names (list (cadr x)) c)))
							(list 'let (list (out-name (cadr x) d)) (expand (cadddr x) (placed-as c d)) e)))
					((let*)
						(let ((x (shape x 3 #f c)))
							(let loop ((bs (bindings (cadr x) c)) (c c))
								(if (null? bs) (body (cdr (cdr x)) c)
									(let* ((e (expand (cadr (car bs)) c)) (d (bind-names (list (car (car bs))) c)))
										(list 'let (list (out-name (car (car bs)) d)) (loop (cdr bs) d) e))))))
					((letrec)
						(let* ((x (shape x 3 #f c)) (bs (bindings (cadr x) c)) (d (bind-names (map car bs) c)))
							(list 'letrec
								(map
									(lambda (b)
										(if (lambda-value? (cadr b) d) (list (out-name (car b) d) (expand (cadr b) d))
											(wrong (at (car b) c) (str "letrec binds only lambdas, and not " (plain (car b))))))
									bs)
								(body (cdr (cdr x)) d))))
					((letrec*)
						(let* ((x (shape x 3 #f c)) (bs (bindings (cadr x) c)) (d (bind-names (map car bs) c)))
							(within (map (lambda (b) (definition (car b) #f (cadr b) d)) bs) d (lambda (c) (body (cdr (cdr x)) c)))))
					((cond) (clauses (cdr (shape x 2 #f c)) c))
					((case)
						(let ((x (shape x 2 #f c))) (naming 'key (expand (cadr x) c) c (lambda (key c) (cases key (cdr (cdr x)) c)))))
					((and) (if (null? (cdr (shape x 1 #f c))) (quoted #t) (conjunction (all-of (cdr x) c) (nothing 'and c))))
					((or)
						(let loop ((xs (cdr (shape x 1 #f c))) (c c))
							(cond
								((null? xs) false)
								((null? (cdr xs)) (expand (car xs) c))
								(else (naming 'it (expand (car xs) c) c (lambda (e c) (this-or e (loop (cdr xs) c))))))))
					((when) (let ((x (shape x 3 #f c))) (list 'if (expand (cadr x) c) (sequence (cdr (cdr x)) c) (nothing 'when c))))
					((unless) (let ((x (shape x 3 #f c))) (list 'if (expand (cadr x) c) (nothing 'unless c) (sequence (cdr (cdr x)) c))))
					((case-lambda) (with-own '(arguments) c (lambda (outs d) (list 'lambda (car outs) (dispatch (cdr (shape x 2 #f c)) (list 'var (car outs)) d)))))
					((quasiquote) (quasi (cadr (shape x 2 2 c)) 0 c))
					((do) (steps (cdr (shape x 2 #f c)) c))
					((syntax-rules) (wrong c "syntax-rules outside of define-syntax"))
					(else (wrong c (str "a definition where an expression has to be: " (spelled (peel (car x))))))))

			# -- Lambdas and scopes
			(define (make-lambda ps xs c)
				(let ((d (bind-names (names-of ps) (at ps c))))
					(define (outs ps) (cond ((pair? ps) (cons (out-name (car ps) d) (outs (cdr ps)))) ((null? ps) '()) (else (out-name ps d))))
					(list 'lambda (outs (peel ps)) (body xs (placed-as c d)))))
			(define (named-let name bs xs c)
				(let* ((d (bind-names (list name) c)) (out (out-name name d)))
					(list 'letrec (list (list out (make-lambda (map car bs) xs d))) (cons 'call (cons (list 'var out) (all-of (map cadr bs) c))))))

			# -- Definitions. 1 is `(OUT NUMBER MAKE X)`: MAKE makes a lambda of the context, or is #f and the value is the form X
			(define (definition name make x c) (list (out-name name c) (number name c) make x))

			# the definitions that XS begin with, in the innermost scope of C, which gets their names: (K XS C DEFINITIONS)
			(define (scan xs c k)
				# USED has the names in front of the forms so far
				(let loop ((xs xs) (c c) (ds '()) (used '()))
					(if (null? xs) (k xs c (reverse ds))
						(let* ((r (reveal (car xs) c)) (x (car r)) (d (cdr r)) (rest (cdr xs)) (used (with-first (peel (car xs)) used)))
							(define (bound name d)
								(if (any (lambda (u) (same? u (peel name))) used) (wrong (at name d) (str "used before its definition: " (spelled (peel name)))) (bind-name name d)))
							(define (define-as name make value)
								(let ((d (bound name d))) (loop rest d (cons (definition name make value d) ds) used)))
							(case (form-of x d)
								((begin) (loop (append (cdr (shape x 1 #f d)) rest) d ds used))
								((define)
									(let* ((x (shape x 3 #f d)) (head (peel (cadr x))))
										(if (pair? head)
											(define-as (car head) (lambda (c) (make-lambda (cdr head) (cdr (cdr x)) (placed-as d c))) #f)
											(let ((e (caddr (shape x 3 3 d)))) (define-as (cadr x) #f (put-at (place-of e (car d)) (peel e)))))))
								((define-syntax)
									(let* ((x (shape x 3 3 d)) (r (reveal (caddr x) d)) (name (peel (cadr x))) (named (bound (cadr x) (cdr r))))
										(if (eq? (form-of (car r) (cdr r)) 'syntax-rules)
											(loop rest (enter name (list 'macro (level d) name (make-rules (cdr (car r)) (cdr r))) named) ds used)
											(wrong d "define-syntax takes syntax-rules only"))))
								((define-record-type)
									(let next ((l (record x d)) (d d) (ds ds))
										(if (null? l) (loop rest d ds used)
											(let ((d (bound (car (car l)) d))) (next (cdr l) d (cons (definition (car (car l)) (cdr (car l)) #f d) ds))))))
								(else (k xs c (reverse ds))))))))
			# DS in groups, each `(LAMBDAS? (OUT E) ...)`: lambdas side by side see each other, a value sees what is before it
			(define (layers ds c)
				(define (lambda? d) (or (caddr d) (lambda-value? (cadddr d) c)))
				(define (made d c) (list (car d) (if (caddr d) ((caddr d) c) (expand (cadddr d) c))))
				(define (before ds) (leave-late (if (null? ds) #f (cadr (car ds))) c))
				(let loop ((ds ds))
					(cond
						((null? ds) '())
						((lambda? (car ds))
							(let split ((l ds) (group '()))
								(if (and (pair? l) (lambda? (car l))) (split (cdr l) (cons (car l) group))
									(let ((d (before l))) (cons (cons #t (map (lambda (x) (made x d)) (reverse group))) (loop l))))))
						(else (cons (list #f (made (car ds) (before ds))) (loop (cdr ds)))))))
			(define (within ds c k)
				(foldr
					(lambda (l e) (if (car l) (list 'letrec (cdr l) e) (list 'let (list (car (cadr l))) e (cadr (cadr l)))))
					(k c) (layers ds c)))
			(define (body xs c)
				(scan xs (inside c)
					(lambda (xs d ds) (if (null? xs) (wrong c "a body without an expression") (within ds (placed-as c d) (lambda (c) (sequence xs c)))))))

			# -- Choices
			(define (clauses xs c)
				(if (null? xs) (nothing 'cond c)
					(let ((l (clause (car xs) c)) (d (at (car xs) c)))
						(cond
							((word? (car l) 'else d) (if (null? (cdr xs)) (sequence (cdr l) d) (wrong d "else before another clause")))
							((null? (cdr l)) (naming 'it (expand (car l) d) c (lambda (e c) (this-or e (clauses (cdr xs) c)))))
							((receiver? l d)
								(naming 'it (expand (car l) d) c
									(lambda (e c) (list 'if e (list 'call (expand (caddr (shape l 3 3 d)) (placed-as d c)) e) (clauses (cdr xs) c)))))
							(else (list 'if (expand (car l) d) (sequence (cdr l) d) (clauses (cdr xs) c)))))))
			(define (cases key xs c)
				# whether KEY is `eqv?` to the constant X
				(define (key-is x d)
					(let* ((v (written x d)) (n (cadr v)))
						(cond
							((by-eq? n) (prim 'eq? key v))
							((integer? n) (list 'if (prim 'integer? key) (prim '= key v) false))
							(else (wrong (at x d) "case takes no constant that eqv? is false of, see equal?")))))
				(if (null? xs) (nothing 'case c)
					(let* ((l (clause (car xs) c)) (d (at (car xs) c)) (then (if (receiver? l d) (list 'call (expand (caddr (shape l 3 3 d)) d) key) (sequence (cdr l) d))))
						(cond
							((not (word? (car l) 'else d))
								(let ((tests (map (lambda (x) (key-is x d)) (list-of (car l) d))))
									(if (null? tests) (cases key (cdr xs) c) (list 'if (either tests) then (cases key (cdr xs) c)))))
							((null? (cdr xs)) then)
							(else (wrong d "else before another clause"))))))
			# the 1st of the clauses XS of case-lambda whose parameters fit the list ARGS
			(define (dispatch xs args c)
				(define (fits ps l)
					(cond ((pair? ps) (list 'if (prim 'pair? l) (fits (cdr ps) (prim 'cdr l)) false)) ((null? ps) (prim 'null? l)) (else (quoted #t))))
				(define (parts ps l) (cond ((pair? ps) (cons (prim 'car l) (parts (cdr ps) (prim 'cdr l)))) ((null? ps) '()) (else (list l))))
				(if (null? xs) (complaint "case-lambda: no clause for these arguments")
					(let* ((l (clause (car xs) c)) (ps (peel (car l))))
						(list 'if (fits ps args) (cons 'call (cons (make-lambda (names-of ps) (cdr l) (at (car xs) c)) (parts ps args)))
							(dispatch (cdr xs) args c)))))

			# -- Lists with holes; X is in N quasiquotes more than there are commas around it
			(define (quasi x n c)
				(let* ((c (at x c)) (x (peel x)))
					(define (marked? x w) (and (pair? x) (word? (car x) w c) (shape x 2 2 c)))
					(define (kept n) (joined (written (car x) c) (quasi (cdr x) n c)))
					(cond
						((not (pair? x)) (written x c))
						((marked? x 'unquote) (if (= n 0) (expand (cadr x) c) (kept (- n 1))))
						((marked? x 'unquote-splicing) (if (= n 0) (wrong c ",@ outside of a list") (kept (- n 1))))
						((and (eq? (form-of x c) 'quasiquote) (= (pairs x) 2)) (kept (+ n 1)))
						((and (= n 0) (marked? (peel (car x)) 'unquote-splicing))
							(let ((e (expand (cadr (peel (car x))) (at (car x) c))) (r (quasi (cdr x) n c))) (if (equal? r (quoted '())) e (appended e r c))))
						(else (joined (quasi (car x) n c) (quasi (cdr x) n c))))))

			# -- Actions
			(define (steps xs c)
				(let* ((x (peel (car xs))) (d (at (car xs) c)) (named (and (pair? x) (word? (car x) '<- d))))
					(define (binding a f) (prim 'typed (quoted 'bind) (prim 'cons a f)))
					(cond
						((and named (null? (cdr xs))) (wrong d "do ends with a name for a result"))
						(named
							(let* ((x (shape x 3 3 d)) (inner (bind-names (list (cadr x)) d)))
								(binding (action (caddr x) d) (list 'lambda (list (out-name (cadr x) inner)) (steps (cdr xs) (placed-as c inner))))))
						((null? (cdr xs)) (action (car xs) c))
						(else (binding (action (car xs) c) (with-own '(_) c (lambda (outs d) (list 'lambda outs (steps (cdr xs) d)))))))))
			# X as a step
			(define (action x c)
				(let* ((e (expand x c)) (v (constant-of e)))
					(cond
						((not v) e)
						((= (length v) 4) (wrong (cons (caddr v) (cdr c)) (str "no action where nothing is taken, see when-do: " (cadddr v))))
						(else (wrong (at x c) "a constant is no action")))))
			(list scan layers)))
		(define scan (car knot))
		(define layers (cadr knot))))
