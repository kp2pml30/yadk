# prepare.scm FILE SOURCE ENTRY: makes ENTRY, a program that (fix main) runs for FILE, the text of
# which is SOURCE. Prints the directory its libraries are in, its library name, #false for a program,
# and the F of its (theorem F ...) forms, each with a 0 after it
(import (core text) (fix cst) (fix read) (ya sys))

(define (main sys)
	(lets ((fs (sys-fs sys)) (args (cdr (command-line sys))) (file (car args)) (entry (caddr args)) (bv (read-file fs (cadr args)))
			(problem (if bv (or (read-problem file bv) (encoding-problem file (read-cst bv))) (msg file ": cannot read it"))) (dir (reverse (cdr (reverse (split-char file #\/))))))
		(define (refuse . parts) (write-stdout sys (string-append (msg* parts) "\n")) 1)
		# what the library with declarations ds exports as F, or #false
		(define (exported ds)
			(let ((e (find (λ (e) (or (eq? e 'F) (and (list? e) (= (length e) 3) (eq? (caddr e) 'F)))) (foldr append '() (map cdr (filter (λ (x) (and (list? x) (pair? x) (eq? (car x) 'export))) ds))))))
				(if (pair? e) (cadr e) e)))
		(define (text s) (list->bytevector (string->bytes s)))
		(define (make base library unit chunks)
			(if (write-file fs entry chunks)
				(begin (write-stdout sys (foldr (λ (x s) (string-append x (list->string (list 0)) s)) "" (list base (msg library) (msg unit)))) 0)
				(refuse "cannot write " entry)))
		(if problem
			(refuse problem)
			(lets ((c (read-cst bv)) (nodes (node-children (cst-root c))) (forms (map (λ (x) (cst-datum c x)) nodes))
					(main (find (λ (x) (and (list? x) (= (length x) 3) (equal? (take x 2) '(define main)) (pair? (caddr x)) (eq? (car (caddr x)) 'proof-main))) forms))
					(libraries (filter (λ (x) (and (list? x) (> (length x) 1) (eq? (car x) 'define-library) (list? (cadr x)))) forms))
					(path (λ (x) (map (λ (w) (msg w)) (cadr x))))
					(here (find (λ (x) (let ((p (path x)) (f (split-char file #\/))) (and (< (length p) (length f)) (equal? (list-tail f (- (length f) (length p))) (append (reverse (cdr (reverse p))) (list (string-append (last p "") ".scm"))))))) libraries)))
				(cond
					(main
						(make (join "/" dir) #false (cadr (caddr main))
							(list bv (text (msg "\n(import (fix main))\n(define main (fix-main " (cadr (caddr main)) "))\n")))))
					((not here)
						(if (null? libraries)
							(refuse file ": no proofs to fix: it is no program with (define main (proof-main F)), and no library")
							(refuse file ": library " (cadr (car libraries)) " is not in the file of its name, " (join "/" (path (car libraries))) ".scm")))
					((not (exported (cddr here)))
						(refuse file ": no proofs to fix: the library exports no F"))
					(else
						(make (join "/" (take dir (- (length dir) (- (length (path here)) 1)))) (cadr here) (exported (cddr here))
							(list (text (msg "(import (fix main) (prefix (only " (cadr here) " F) top:))\n(define main (fix-main top:F))\n"))))))))))
