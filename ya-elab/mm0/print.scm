# Declarations back to .mm0 text. Math is printed with minimal parentheses from the first notation
# of each term, in the environment the declaration was parsed in; coercions are left implicit

(define-library (mm0 print)
	(import (owl toplevel) (mm0 error) (mm0 lex) (mm0 env))
	(export print-decl print-expr)
	(begin
		(define (append-map f xs) (foldr (lambda (x acc) (append (f x) acc)) '() xs))

		(define (join-words ws)
			(if (null? ws)
				""
				(string-concatenate (cons (car ws) (append-map (lambda (w) (list " " w)) (cdr ws))))))

		(define (last-byte s) (let ((c (string-ref s (- (string-length s) 1)))) (if (< c 256) c 0)))
		(define (first-byte s) (let ((c (string-ref s 0))) (if (< c 256) c 0)))

		# Tokens joined by spaces, but none after a left delimiter or before a right one: the math
		# lexer splits there anyway
		(define (join-tokens env toks)
			(let ((delims (env-delims env)))
				(let loop ((ts toks) (out '()))
					(cond
						((null? ts) (string-concatenate (reverse out)))
						((or (null? out) (delim-left? delims (last-byte (car out))) (delim-right? delims (first-byte (car ts))))
							(loop (cdr ts) (cons (car ts) out)))
						(else (loop (cdr ts) (cons (car ts) (cons " " out))))))))

		(define (expr-tokens env e p)
			(define (wrap yes toks) (if yes (cons "(" (append toks (list ")"))) toks))
			(let walk ((e e) (p p))
				(if (symbol? e)
					(list (symbol->string e))
					(let ((nota (env-nota env (car e))) (args (cdr e)))
						(cond
							((eq? nota 'coercion) (walk (car args) p))
							(nota
								(wrap (prec<? (car nota) p)
									(append-map
										(lambda (l)
											(if (eq? (car l) 'const)
												(list (symbol->string (cdr l)))
												(walk (list-ref args (cadr l)) (cddr l))))
										(cadr nota))))
							((null? args) (list (symbol->string (car e))))
							(else
								(wrap (prec<? app-prec p)
									(cons (symbol->string (car e)) (append-map (lambda (a) (walk a 'max)) args)))))))))

		(define (print-expr env e)
			(string-append "$ " (join-tokens env (expr-tokens env e 0)) " $"))

		(define (deps-words ds) (map show ds))

		(define (binder-text b)
			(let ((inner (join-words (cons (string-append (show (binder-name b)) ":") (cons (show (binder-sort b)) (deps-words (binder-deps b)))))))
				(if (eq? (binder-kind b) 'bound)
					(string-append "{" inner "}")
					(string-append "(" inner ")"))))

		(define (type-text ty) (join-words (cons (show (car ty)) (deps-words (cadr ty)))))
		(define (prec-text p) (show p))
		(define (const-text tok) (string-append "$" (symbol->string tok) "$"))
		(define (chars-text cs) (string-append "$ " (join-words (map (lambda (c) (list->string (list c))) cs)) " $"))

		# NAME binders ...: TAIL;
		(define (head kw name parts tail)
			(string-append (join-words (cons kw (cons (show name) parts))) ": " tail ";\n"))

		# One statement, with its newline
		(define (print-decl env d)
			(let ((name (decl-name d)))
				(case (decl-kind d)
					((sort) (string-append (join-words (append (map show (caddr d)) (list "sort" (show name)))) ";\n"))
					((term) (head "term" name (map binder-text (term-args d)) (type-text (term-ret d))))
					((def)
						(let ((args (list-ref d 2)) (ret (list-ref d 3)) (dummies (list-ref d 4)) (value (list-ref d 5)))
							(head "def" name
								(append (map binder-text args)
									(map (lambda (x) (string-append "(." (show (car x)) ": " (show (cadr x)) ")")) dummies))
								(if value
									(string-append (type-text ret) " = " (print-expr env value))
									(type-text ret)))))
					((axiom theorem)
						(let ((args (list-ref d 2)) (hyps (list-ref d 3)) (concl (list-ref d 4)))
							(head (show (decl-kind d)) name
								(append (map binder-text args)
									(map (lambda (h) (string-append "(" (show (car h)) ": " (print-expr env (cadr h)) ")")) hyps))
								(print-expr env concl))))
					((delimiter)
						(string-append "delimiter " (chars-text (cadr d))
							(if (caddr d) (string-append " " (chars-text (caddr d))) "") ";\n"))
					((prefix infixl infixr)
						(head (show (decl-kind d)) name '()
							(string-append (const-text (caddr d)) " prec " (prec-text (cadddr d)))))
					((coercion) (head "coercion" name '() (string-append (show (caddr d)) " > " (show (cadddr d)))))
					((notation)
						(let ((args (list-ref d 2)) (ret (list-ref d 3)) (lits (list-ref d 4)))
							(head "notation" name (map binder-text args)
								(string-append (type-text ret) " = "
									(join-words
										(map
											(lambda (l)
												(if (eq? (car l) 'const)
													(string-append "(" (const-text (cadr l)) ": " (prec-text (caddr l)) ")")
													(show (cadr l))))
											lits))))))
					((input output)
						(head (show (decl-kind d)) name '()
							(join-words (map (lambda (i) (if (symbol? i) (show i) (print-expr env (cadr i)))) (caddr d)))))
					((import) (string-append "import \"" name "\";\n")))))))
