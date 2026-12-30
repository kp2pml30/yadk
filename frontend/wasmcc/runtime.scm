# The runtime as the front reads it: the words of the form `entries` of instance.myair, then the records of rank 1, without the blocks `module` and `instantiate`, which
# have to be the last ones
# Usage: ya-elab -I elab -I . runtime.scm INSTANCE TEXT EXPORT OUT, where TEXT is the runtime as YAIR text and EXPORT the name of the function to run
(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip)
	(only (backend baseline tests seal) read-with-seals) (backend baseline tests records))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)) (export (string->bytes (caddr args))))
		(define (text-of name) (or (read-file-string fs name) (error "runtime: cannot read" name)))
		(define (forms name tag) (filter (λ (d) (and (pair? d) (eq? (car d) tag))) (map strip (read-datums name (string->bytes (text-of name))))))
		(define names (map cadr (forms (cadr args) 'block)))
		(define (number-of name)
			(let loop ((l names) (i 0)) (cond ((null? l) (error "runtime: no block" name)) ((eq? (car l) name) i) (else (loop (cdr l) (+ i 1))))))
		(define kept (- (length names) 2))
		(define fields (cddr (car (filter (λ (d) (eq? (cadr d) 'entries)) (forms (car args) 'struct)))))
		(if (not (equal? (list-tail names kept) '(module instantiate))) (error "runtime: the last blocks are not module and instantiate" names))
		(if (> (length export) 8) (error "runtime: the name of an export has at most 8 octets" (caddr args)))
		(let loop ((rs (split-records (list-tail (numbers (object-records-of (read-with-seals (cadr args) (text-of (cadr args))))) 8))) (done '()))
			(if (and (= (car (car rs)) 37) (= (list-ref (car rs) 4) kept))
				(let ((records (foldr words '() (reverse done))))
					(write-file fs (cadddr args)
						(words
							(map
								(λ (f)
									(case f
										((octets) (length records))
										((blocks) kept)
										((exports) (if (memq f names) (number-of f) 0))
										((export) (foldr (λ (c n) (+ c (* 256 n))) 0 export))
										(else (number-of f))))
								fields)
							records)))
				(loop (cdr rs) (cons (car rs) done))))
		0))
