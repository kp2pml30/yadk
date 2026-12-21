# What the source of a unit's library (core file) shows an importer. Its skeleton is the source with
# the proofs of its theorem forms left out, so without comments: statements, definitions, sorts,
# notations, axioms, options, generators and every other form, with their order and visibility.
# The values a library exports are made by its forms, and its proofs are in its F only, so 2 sources
# with 1 skeleton, on imports that show the same, show the same when no code can look into an F:
# - the library is import, export and begin terms. The first form with F is (define F (unit NAME));
#   after it F, and an F imported, under any name, are only where a declaration form or import-unit
#   takes them or quotes them itself (binders, names). Data a form quotes has them only where the form
#   surely binds no variable quote (keeps-quote?), or is a proof's: proof terms have variables F
# - it exports no F imported
# - it has no macro of its own, which could take a quote apart, nor *toplevel*, nor an import in its
#   body, and neither defines nor imports another value under the name of a form that takes an F or
#   quotes (binds-form?); (core cache) leaves out those importing a macro of a library not of the image
# A library that is not such has no skeleton

(define-library (core source)
	(import (owl toplevel) (only (ya hash) blake3) (only (ya fasl) fasl-encode) (core imports))
	(export bound-name binds-form? skeleton-hash)
	(begin
		# what import set calls name, exported by its library, or #false
		(define (bound-name set name)
			(if (and (pair? set) (memq (car set) '(only except prefix rename)) (pair? (cdr set)) (pair? (cadr set)))
				(let ((n (bound-name (cadr set) name)) (xs (cddr set)))
					(case (car set)
						((only) (and (memq n xs) n))
						((except) (and (not (memq n xs)) n))
						((prefix) (and n (string->symbol (string-append (symbol->string (car xs)) (symbol->string n)))))
						(else (let ((x (assq n xs))) (if x (cadr x) n)))))
				name))

		(define syntax-names
			'(quote quasiquote unquote unquote-splicing define-syntax let-syntax letrec-syntax syntax-rules _define-macro
				*toplevel* import define-library))

		(define declaration-names
			'(theorem axiom def sort term notation coercion prefix infixl infixr set-option tactic delimiter frozen generate lisp-step))

		# the names whose meaning a skeleton rests on
		(define form-names (append '(import-unit unit define define-values begin export) (append declaration-names syntax-names)))

		# whether import set may bind one of form-names to something else, image? whether its library is
		# the image's, whose own names are taken as they are
		(define (binds-form? set image?)
			(define (binds? set n)
				(if (and (pair? set) (memq (car set) '(only except prefix rename)) (pair? (cdr set)) (pair? (cadr set)))
					(let ((in (cadr set)) (xs (cddr set)))
						(case (car set)
							((only) (and (memq n xs) (binds? in n)))
							((except) (and (not (memq n xs)) (binds? in n)))
							((prefix)
								(lets ((p (string->list (symbol->string (car xs)))) (s (string->list (symbol->string n))) (k (length p)))
									(and (< k (length s)) (equal? p (take s k)) (or (> k 0) (binds? in n)))))
							(else (or (any (λ (x) (eq? (cadr x) n)) xs) (and (not (assq n xs)) (binds? in n))))))
					(not image?)))
			(any (λ (n) (binds? set n)) form-names))

		(define (form? x head) (and (pair? x) (eq? (car x) head) (pair? (cdr x)) (null? (cddr x))))

		# whether code x binds no variable quote, as far as the forms known here show
		(define (keeps-quote? x)
			(define (name? x) (and (symbol? x) (not (eq? x 'quote))))
			(define (formals? x)
				(or (null? x) (name? x) (and (pair? x) (name? (car x)) (formals? (cdr x)))))
			(define (binding? x)
				(and (list? x) (pair? x)
					(let ((x (reverse x))) (and (code? (car x)) (all name? (cdr x))))))
			(define (codes? xs) (and (list? xs) (all code? xs)))
			(define (code? x)
				(cond
					((not (pair? x)) (not (eq? x 'quote)))
					((form? x 'quote) #t)
					((not (and (list? x) (pair? (cdr x)))) (and (null? (cdr x)) (code? (car x))))
					(else
						(case (car x)
							((lambda λ define) (and (formals? (cadr x)) (codes? (cddr x))))
							((let let* letrec letrec* lets)
								(let ((xs (if (name? (cadr x)) (cddr x) (cdr x))))
									(and (pair? xs) (list? (car xs)) (all binding? (car xs)) (codes? (cdr xs)))))
							((cond) (all codes? (cdr x)))
							((case) (and (code? (cadr x)) (all (λ (c) (and (pair? c) (codes? (cdr c)))) (cddr x))))
							# the other forms that bind what is directly in them
							((rlambda _define define-values define-record-type case-lambda guard do quasiquote) #f)
							# a call, or a form whose bindings start with a list, which is no name
							(else (and (symbol? (car x)) (codes? x)))))))
			(code? x))

		# whether code x has none of names, and data it quotes one of quoted only where quote quotes
		(define (clean? x names quoted)
			(define (code x)
				(cond
					((symbol? x) (not (memq x names)))
					((form? x 'quote) (data (cadr x)))
					((form? x 'quasiquote) (template (cadr x)))
					((pair? x) (and (code (car x)) (rest (cdr x))))
					((vector? x) (all code (vector->list x)))
					(else #t)))
			(define (rest xs)
				(if (pair? xs) (and (code (car xs)) (rest (cdr xs))) (code xs)))
			(define (data x)
				(cond
					((symbol? x) (not (memq x quoted)))
					((pair? x) (and (data (car x)) (data (cdr x))))
					((vector? x) (all data (vector->list x)))
					(else #t)))
			# what is unquoted at any depth is taken as code
			(define (template x)
				(cond
					((or (form? x 'unquote) (form? x 'unquote-splicing)) (code (cadr x)))
					((symbol? x) (data x))
					((pair? x) (and (template (car x)) (template (cdr x))))
					((vector? x) (all template (vector->list x)))
					(else #t)))
			(or (code x) (and (pair? quoted) (clean? x names (list)) (keeps-quote? x))))

		# the parts of declaration form x its macro evaluates, or #false
		(define (form-code x)
			(let ((n (length x)))
				(case (car x)
					((theorem) (and (<= 6 n 7) (list-tail x (- n 2))))
					((axiom) (and (= n 5) (list-tail x 4)))
					((def) (cond ((= n 5) '()) ((<= 6 n 7) (list-tail x (- n 1))) (else #f)))
					((sort term notation coercion) '())
					((prefix infixl infixr) (and (= n 5) (list (list-ref x 3))))
					((set-option tactic) (and (= n 4) (list-tail x 3)))
					((delimiter frozen generate lisp-step) (cddr x))
					(else #f))))

		# whether form x, not of F, leaves F, the Fs imported and form-names alone
		(define (other-form? x fs)
			(define (formals-ok? x)
				(cond
					((pair? x) (and (formals-ok? (car x)) (formals-ok? (cdr x))))
					(else (not (memq x form-names)))))
			(and (clean? x (append fs syntax-names) fs)
				(if (and (pair? x) (memq (car x) '(define define-values)) (pair? (cdr x)))
					(formals-ok? (cadr x))
					(clean? x form-names '()))))

		(define (unit-definition? x)
			(and (list? x) (= (length x) 3) (eq? (car x) 'define) (eq? (cadr x) 'F) (form? (caddr x) 'unit) (string? (cadr (caddr x)))))

		# form x of a library whose F is defined, a theorem without its proof, or #false. Nobody sees what
		# a proof makes of its own unit's F, and proof terms have variables called F: quoted there, F stays
		(define (form-skeleton x imported)
			(define fs (cons 'F imported))
			(cond
				((not (and (list? x) (pair? x) (pair? (cdr x)) (eq? (cadr x) 'F))) (and (other-form? x fs) x))
				((eq? (car x) 'import-unit)
					(and (= (length x) 3) (symbol? (caddr x)) (not (eq? (caddr x) 'F)) x))
				(else
					(lets ((code (form-code x)) (names (append fs syntax-names)) (ok? (λ (c) (clean? c names fs))))
						(cond
							((not code) #f)
							((eq? (car x) 'theorem)
								(let ((pf (cadr code)))
									(and (ok? (car code))
										# (proof ...) is data whatever it has, as the macro quotes it
										(or (and (pair? pf) (eq? (car pf) 'proof)) (clean? pf names imported))
										(take x (- (length x) 1)))))
							(else (and (all ok? code) x)))))))

		(define (body-skeleton forms imported)
			(let loop ((xs forms) (unit? #f) (out '()))
				(if (null? xs)
					(and unit? (reverse out))
					(lets ((x (car xs)) (start? (and (not unit?) (unit-definition? x)))
							(s (cond (start? x) (unit? (form-skeleton x imported)) (else (and (other-form? x (cons 'F imported)) x)))))
						(and s (loop (cdr xs) (or unit? start?) (cons s out)))))))

		# the skeleton of the library that is forms, a file's, or #false; imported are the names its
		# import sets give the F of other libraries
		(define (unit-skeleton forms imported)
			(define (term-ok? t)
				(and (list? t) (pair? t)
					(case (car t)
						((import begin) #t)
						((export) (all (λ (x) (and (symbol? x) (not (memq x imported)))) (cdr t)))
						(else #f))))
			(and (list? forms) (= (length forms) 1) (list? (car forms)) (> (length (car forms)) 2) (eq? (car (car forms)) 'define-library)
				(not (memq 'F imported))
				(let ((terms (cddr (car forms))))
					(and (all term-ok? terms)
						(let ((body (body-skeleton (foldr append '() (map cdr (filter (λ (t) (eq? (car t) 'begin)) terms))) imported)))
							(and body
								(list (cadr (car forms)) (map (λ (t) (if (eq? (car t) 'begin) (length t) t)) terms) body)))))))

		# the hash of the skeleton of the library in bytes, or #false
		(define (skeleton-hash bytes imported)
			(let ((x (unit-skeleton (source-forms bytes) imported)))
				(and x (blake3 (fasl-encode x)))))))
