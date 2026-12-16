# ya-lisp ya-elab/r111/alter-entry.scm CACHE KEY HOW
# A unit's cache entry with its last object, a theorem's, changed as HOW says, and its sum right again
# (unit-mmb.sh): what the writer does not make, but a reader must take for no entry or report
(import (owl toplevel) (ya sys) (ya fasl) (ya hash) (ya cache))

(define (change how x)
	(define (field i v) (append (take x i) (cons v (drop x (+ i 1)))))
	(case how
		((name) (field 1 'other))
		((kind) (field 0 'term))
		((sort) (list 'sort (cadr x) 0))
		((short) (take x 5))
		((atom) 'thm)
		((chunk) (bytevector 40 41))
		((improper) (cons 'thm (cons (cadr x) 'end)))
		((ref-op) (field 2 (map (λ (r) (cons 'nothing (cdr r))) (caddr x))))
		((ref-name) (field 2 (map (λ (r) (cons (car r) 1)) (caddr x))))
		((no-refs) (field 2 '()))
		((nargs) (field 3 (+ (cadddr x) 1)))
		((ret) (field 4 '(wff . #t)))
		((data) (field 5 'data))
		((zero) (field 5 '((0))))
		((statement) (field 6 #xff))
		((body) (field 7 '((body))))
		((vars) (field 8 '("a")))
		((hyps) (field 9 #f))
		# as the writer makes them, but citing what is not there
		((cites) (field 2 (map (λ (r) (cons (car r) 'nowhere)) (caddr x))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (cache (make-cache (sys-fs sys) (car args))) (key (cadr args))
			(how (string->symbol (caddr args)))
			(old (fasl-decode (caddr (cache-lookup cache key #f)))) (objects (reverse (car old)))
			(blob
				(fasl-encode
					(cons
						(reverse (if (eq? how 'missing) (cdr objects) (cons (change how (car objects)) (cdr objects))))
						(cdr old)))))
		(if (cache-store cache key (list key (blake3 blob) blob)) 0 1)))
