# The math parser of mm0-c (parser.c, prefix_expr / lhs_expr): precedence climbing over the
# notations in scope, with coercions inserted and bound arguments checked. Tokens are
# (symbol . offset); a context maps a variable to (bound|reg|dummy . SORT)

(define-library (mm0 math)
	(import (owl toplevel) (mm0 error) (mm0 env))
	(export parse-math coerce coerce-provable open-paren close-paren)
	(begin
		(define open-paren (string->symbol "("))
		(define close-paren (string->symbol ")"))

		(define (msg . parts) (string-concatenate (map show parts)))

		# fail: kind offset message -> never returns
		(define (coerce env e from to fail at)
			(let ((path (env-coercion env from to)))
				(if path
					(fold (lambda (e c) (list c e)) e path)
					(fail 'sort at (msg "expected sort " to ", found " from)))))

		(define (coerce-provable env e from fail at)
			(let ((path (env-provable-path env from)))
				(if path
					(fold (lambda (e c) (list c e)) e path)
					(fail 'sort at (msg "sort " from " is not provable and has no coercion to a provable sort")))))

		# expression and sort of toks, which end at offset end
		(define (parse-math env ctx toks end fail)
			(define (at ts) (if (null? ts) end (cdar ts)))

			(define (argument e s binder pos)
				(if (eq? (binder-kind binder) 'bound)
					(let ((v (and (symbol? e) (get ctx e #f))))
						(cond
							((not (and v (memq (car v) '(bound dummy))))
								(fail 'binder pos (msg "expected a bound variable of sort " (binder-sort binder))))
							((not (eq? (cdr v) (binder-sort binder)))
								(fail 'sort pos (msg "expected a bound variable of sort " (binder-sort binder) ", found " (cdr v))))
							(else e)))
					(coerce env e s (binder-sort binder) fail pos)))

			(define (app term d args)
				(values (cons term args) (car (term-ret d))))

			# literals of a prefix notation: (const . tok) or (var i . prec); args by index
			(define (literals term lits ts)
				(let* ((d (env-term env term)) (binders (term-args d)))
					(let loop ((lits lits) (ts ts) (got '()))
						(cond
							((null? lits)
								(lets ((e s (app term d (map (lambda (i) (cdr (assq i got))) (iota 0 1 (length binders))))))
									(values e s ts)))
							((eq? (caar lits) 'const)
								(if (and (pair? ts) (eq? (caar ts) (cdar lits)))
									(loop (cdr lits) (cdr ts) got)
									(fail 'math (at ts) (msg "expecting " (cdar lits)))))
							(else
								(let ((i (cadar lits)) (pos (at ts)))
									(lets ((e s ts (expr (cddar lits) ts)))
										(loop (cdr lits) ts (cons (cons i (argument e s (list-ref binders i) pos)) got)))))))))

			(define (prefix p ts)
				(if (null? ts) (fail 'math end "expecting an expression"))
				(let ((tok (caar ts)) (pos (cdar ts)) (ts (cdr ts)))
					(cond
						((eq? tok open-paren)
							(lets ((e s ts (expr 0 ts)))
								(if (and (pair? ts) (eq? (caar ts) close-paren))
									(values e s (cdr ts))
									(fail 'math (at ts) "expecting )"))))
						((env-prefix env tok)
							=> (lambda (info)
								(if (prec<? (cadr info) p)
									(fail 'math pos (msg "notation " tok " has precedence " (cadr info) ", below " p)))
								(literals (car info) (caddr info) ts)))
						((get ctx tok #f) => (lambda (v) (values tok (cdr v) ts)))
						((env-term env tok)
							=> (lambda (d)
								(let ((binders (term-args d)))
									(if (and (pair? binders) (prec<? app-prec p))
										(fail 'math pos (msg "application of " tok " at precedence " p " needs parentheses")))
									(let loop ((bs binders) (ts ts) (args '()))
										(if (null? bs)
											(lets ((e s (app tok d (reverse args)))) (values e s ts))
											(let ((pos (at ts)))
												(lets ((e s ts (expr 'max ts)))
													(loop (cdr bs) ts (cons (argument e s (car bs) pos) args)))))))))
						(else (fail 'math pos (msg "unknown token " tok))))))

			(define (lhs p e s ts)
				(let ((info (and (pair? ts) (env-infix env (caar ts)))))
					(if (and info (not (prec<? (cadr info) p)))
						(let* ((term (car info)) (q (cadr info)) (d (env-term env term)) (binders (term-args d))
								(lpos (at ts)) (ts (cdr ts)) (rpos (at ts)))
							(lets ((e2 s2 ts (expr (if (caddr info) q (+ q 1)) ts))
									(e s (app term d (list (argument e s (car binders) lpos) (argument e2 s2 (cadr binders) rpos)))))
								(lhs p e s ts)))
						(values e s ts))))

			(define (expr p ts)
				(lets ((e s ts (prefix p ts))) (lhs p e s ts)))

			(lets ((e s ts (expr 0 toks)))
				(if (pair? ts)
					(fail 'math (at ts) (msg "unexpected token " (caar ts)))
					(values e s))))))
