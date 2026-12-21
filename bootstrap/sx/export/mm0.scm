# The .mm0 of a unit that exports SX programs: its import lines, then the public statements the
# export makes in the environment of those imports, as (mm0 print) prints them. A gate compares it
# with the committed file, which is the model ya-prove checks the unit against
#   (sx-export-mm0 sys PATH EXPORTS)   the text, or #f after a message; an EXPORT is the arguments
#                                      of sx-export: (PROGRAM [PREFIX [DEP-PREFIXES]])
#   (items-mm0 sys PATH GENS)          the same for generators: a GEN maps the env so far to items or a message
(define-library (bootstrap sx export mm0)
	(import (owl toplevel) (ya sys)
		(mm0 error) (mm0 lex) (mm0 env) (mm0 load) (mm0 print)
		(only (bootstrap sx export export) sx-export-items))
	(export sx-export-mm0 items-mm0)
	(begin
		(define (lines s)
			(let loop ((cs (string->list s)) (line '()) (out '()))
				(cond
					((null? cs) (reverse (if (null? line) out (cons (list->string (reverse line)) out))))
					((eqv? (car cs) 10) (loop (cdr cs) '() (cons (list->string (reverse line)) out)))
					(else (loop (cdr cs) (cons (car cs) line) out)))))

		(define (import-line? l) (and (> (string-length l) 7) (equal? (substring l 0 7) "import ")))

		(define (say sys . parts) (write-stderr sys (string-append (string-concatenate parts) "\n")))

		(define (items-mm0 sys path gens)
			(let ((text (read-file-string (sys-fs sys) path)))
				(if (not text)
					(begin (say sys path ": cannot read") #f)
					(lets ((head (string-concatenate (map (λ (l) (string-append l "\n")) (filter import-line? (lines text)))))
							(r cache atoms (load-bytes (sys-fs sys) empty-cache empty-atoms path (list->bytevector (string->bytes head)))))
						(if (mm0-error? r)
							(begin (say sys path ": " (format-error r)) #f)
							(let loop ((ps gens) (env (car r)) (out (list head)))
								(if (null? ps)
									(string-concatenate (reverse out))
									(let ((items ((car ps) env)))
										(if (string? items)
											(begin (say sys path ": " items) #f)
											(let add ((is items) (env env) (out out))
												(cond
													((null? is) (loop (cdr ps) env out))
													(else
														(let* ((d (cadr (car is))) (env2 (env-add env d)))
															(if (fault? env2)
																(begin (say sys path ": " (fault-message env2)) #f)
																(add (cdr is) env2 (if (eq? (car (car is)) 'pub) (cons (print-decl env d) out) out))))))))))))))))

		(define (sx-export-mm0 sys path programs)
			(items-mm0 sys path (map (λ (p) (λ (env) (apply sx-export-items (cons env p)))) programs)))))
