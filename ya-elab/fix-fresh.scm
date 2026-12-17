# fix-fresh.scm record ROOT OUT FILE ...   writes each ROOT/FILE to OUT/FILE with fresh-at of (fix record) for
#                                         fresh: elaborated there, with no result cache or 1 of its own, it
#                                         says on stderr what each call made
# fix-fresh.scm fix LOG ROOT FILE ...      names those dummies in each ROOT/FILE, in place, as LOG has them,
#                                         and drops fresh; prints the calls left for a hand and why. Exit
#                                         status 1 when there are any
# (fix fresh) says what it does. The proof has to be checked again after it: a dummy that is not named
# is an unsolved metavariable then

(import (fix cst) (fix fresh) (only (core text) msg string-prefix? split-char))

(define usage "usage: fix-fresh.scm record ROOT OUT FILE ... | fix LOG ROOT FILE ...\n")

# file as a symbol → ((OFFSET DECL DUMMY ...) ...)
(define (read-log text)
	(fold
		(λ (ff line)
			(if (string-prefix? "(fresh \"" line)
				(lets ((r (read line)) (file (string->symbol (cadr r)))) (put ff file (cons (cddr r) (get ff file '()))))
				ff))
		empty (split-char text #\newline)))

(define (line-of c offset)
	(let loop ((i 0) (n 1)) (if (= i offset) n (loop (+ i 1) (if (eq? (bytevector-u8-ref (cst-bytes c) i) 10) (+ n 1) n)))))

(define (main sys)
	(lets ((fs (sys-fs sys)) (args (cdr (command-line sys))) (mode (and (pair? args) (car args))))
		(define (load root file)
			(lets ((path (string-append root "/" file)) (bv (read-file fs path)) (c (and bv (read-cst bv))))
				(if (cst? c) c (error "cannot read" path))))
		(define (store root file bv)
			(if (not (write-file-atomic fs (string-append root "/" file) bv)) (error "cannot write" file)))
		(cond
			((and (equal? mode "record") (> (length args) 3))
				(for-each (λ (f) (store (caddr args) f (record-calls (load (cadr args) f) f))) (cdddr args))
				0)
			((and (equal? mode "fix") (> (length args) 3))
				(lets ((text (read-file-string fs (cadr args))) (log (read-log (or text (error "cannot read" (cadr args))))) (root (caddr args)))
					(let loop ((files (cdddr args)) (done 0) (left 0))
						(if (null? files)
							(begin
								(write-stdout sys (msg done " calls without fresh, " left " left\n"))
								(if (= left 0) 0 1))
							(lets ((f (car files)) (c (load root f)) (bv said (fix-sites c (get log (string->symbol f) '())))
									(bad (filter cdr said)))
								(if (not (equal? bv (cst-bytes c))) (store root f bv))
								(for-each
									(λ (x)
										(write-stdout sys
											(msg f ":" (line-of c (node-start (site-node (car x)))) ": " (cadr (site-owner c (car x))) ": " (cdr x) "\n")))
									bad)
								(loop (cdr files) (+ done (- (length said) (length bad))) (+ left (length bad))))))))
			(else (write-stderr sys usage) 2))))
