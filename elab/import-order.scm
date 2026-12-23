# import-order.scm ROOT LIB.scm: the paths in ROOT of the libraries that LIB reaches, each after its imports, LIB last
(import (core imports) (core text) (ya sys))

(define (main sys)
	(lets ((fs (sys-fs sys)) (args (cdr (command-line sys))) (root (car args)))
		(define (own? import) (member (caar import) '("core" "mm0" "out")))
		(define (path-of import) (string-append (join "/" (car import)) ".scm"))
		# prints PATH after what it imports, unless SEEN has it or ROOT does not. → SEEN with all of them
		(define (visit seen path)
			(let* ((key (string->symbol path)) (text (and (not (get seen key #f)) (read-file fs (string-append root "/" path)))))
				(if text
					(let ((seen (fold (λ (seen import) (if (own? import) seen (visit seen (path-of import)))) (put seen key #t) (source-imports text))))
						(write-stdout sys (string-append path "\n"))
						seen)
					seen)))
		(visit empty (cadr args))
		0))
