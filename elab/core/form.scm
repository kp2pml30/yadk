# The MM0 text of the forms of proof files (core file): each the statement its form stands for, or a
# message, which starts with !

(define-library (core form)
	(import (owl toplevel) (core text))
	(export assert-text def-text term-text sort-text notation-text coercion-text general-notation-text delimiter-text)
	(begin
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

		(define (type-text ret)
			(cond
				((symbol? ret) (word ret))
				((and (pair? ret) (all symbol? ret)) (join " " (map word ret)))
				(else (string-append "!not a sort: " (word ret)))))

		(define (def-text name binders ret value)
			(let ((b (binders-text binders)) (v (if value (formula-text value) "")))
				(statement "def" (word name) (checked b) (string-append ": " (type-text ret))
					(cond ((not value) "") ((string-prefix? "$ " v) (string-append "= " v)) (else (string-append "!" v))))))

		(define (notation-text kind name token prec)
			(let ((t (formula-text token)))
				(statement kind (string-append (word name) ":") (if (string-prefix? "$ " t) (string-append "$" token "$") (string-append "!" t))
					"prec" (word prec))))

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

		(define (delimiter-text left right)
			(statement "delimiter" (string-append "$ " left " $") (if right (string-append "$ " right " $") "")))

		(define (term-text name binders ret)
			(statement "term" (word name) (checked (binders-text binders)) (string-append ": " (type-text ret))))

		(define (sort-text words) (statement (join " " (map word words))))

		(define (coercion-text name from to)
			(statement "coercion" (string-append (word name) ":") (word from) ">" (word to)))))
