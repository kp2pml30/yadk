# The M-YAIR program in the FILEs, one behind the other, as YAIR text on stdout; with --notes what is known of its forms, 1 in a line
# Usage: main.scm [--notes] FILE ...
(import (owl toplevel) (ya sys) (only (frontend lisp expand read) read-datums) (only (frontend myair expand) expand-program blocks-of notes-of strip)
	(only (frontend myair print) print-blocks))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (notes? (and (pair? args) (equal? (car args) "--notes"))) (names (if notes? (cdr args) args)))
		(define (datums name)
			(let ((text (read-file-string (sys-fs sys) name)))
				(if text (read-datums name (string->bytes text)) (error (str "cannot read as UTF-8: " name)))))
		(define (lines ds r) (foldr (λ (d r) (string-append (str d) "\n" r)) r ds))
		(if (null? names) (error "usage: main.scm [--notes] FILE ..."))
		(lets ((ds (foldr (λ (n r) (append (datums n) r)) '() names)) (out (expand-program ds))
				(all (filter (λ (d) (and (pair? d) (eq? (car d) 'dialect))) (map strip ds)))
				# a span has an object for its owner, so what comes out needs `ref`
				(dialects (append (if (and (member '(dialect span) all) (not (member '(dialect ref) all))) '((dialect ref)) '())
					(filter (λ (d) (not (equal? d '(dialect span)))) all))))
			(if (write-stdout sys (if notes? (lines (notes-of out) "") (lines dialects (print-blocks (blocks-of out))))) 0 1))))
