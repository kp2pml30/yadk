# `syntax-rules`: `(ELLIPSIS WORDS (PATTERN . TEMPLATE) ...)`. A name of a pattern is bound as `(NAME one . FORM)`; before an ellipsis as
# `(NAME many B ...)`, each B what stands behind the name for 1 of the forms
(define-library (frontend lisp expand rules)
	(import (owl toplevel) (only (frontend lisp expand read) peel) (frontend lisp expand scope))
	(export make-rules apply-rules)
	(begin
		# X without places, so that a template has that of its use
		(define (bare x) (let ((x (peel x))) (if (pair? x) (cons (bare (car x)) (bare (cdr x))) x)))
		# the rules that XS, all behind the word `syntax-rules`, write
		(define (make-rules xs c)
			(let* ((xs (bare xs)) (own (and (pair? xs) (name? (car xs)))) (r (if own (cdr xs) xs)))
				(if (not (and (pair? r) (list? (car r)) (all name? (car r)) (list? (cdr r)))) (wrong c "syntax-rules without its list of words"))
				(cons (if own (car xs) '...)
					(cons (car r)
						(map
							(lambda (x)
								(if (and (list? x) (= (length x) 2) (pair? (car x))) (cons (car x) (cadr x)) (wrong c "not a pattern and a template in syntax-rules")))
							(cdr r))))))

		(define (pairs x) (if (pair? x) (+ 1 (pairs (cdr x))) 0))
		# the form X, which uses the macro with the meaning M, as its rules say
		(define (apply-rules m x c)
			(let* ((within (cadr m)) (rules (cadddr m)) (ellipsis (car rules)) (words (cadr rules)) (count (+ (cadr c) 1)))
				(define (alias x) (make-name x within count))
				(define (word? x) (any (lambda (w) (same? w x)) words))
				# the ellipsis is no ellipsis where it is a word
				(define (dots? x) (and (name? x) (if (eq? ellipsis '...) (eq? (spelled x) '...) (same? x ellipsis)) (not (word? x))))
				(define (blank? x) (and (name? x) (eq? (spelled x) '_)))
				(define (repeated? x) (and (pair? (cdr x)) (dots? (cadr x))))
				(define (names p)
					(cond
						((pair? p) (append (names (car p)) (names (cdr p))))
						((and (name? p) (not (word? p)) (not (dots? p)) (not (blank? p))) (list p))
						(else '())))
				# B with what the names of P are in X, or #f
				(define (match p x b)
					(let ((y (peel x)))
						(cond
							((name? p)
								(cond
									((word? p) (and (name? y) (same-meaning? (meaning y c) (meaning (alias p) c)) b))
									((blank? p) b)
									(else (cons (cons p (cons 'one x)) b))))
							((not (pair? p)) (and (equal? p y) b))
							((repeated? p)
								(let ((n (- (pairs y) (pairs (cdr (cdr p))))))
									(and (>= n 0)
										(let loop ((n n) (y y) (l '()))
											(if (= n 0)
												(match (cdr (cdr p)) y (append (map (lambda (name) (gathered name (reverse l))) (names (car p))) b))
												(let ((e (match (car p) (car y) '()))) (and e (loop (- n 1) (cdr y) (cons e l)))))))))
							(else (and (pair? y) (let ((b (match (car p) (car y) b))) (and b (match (cdr p) (cdr y) b))))))))
				(define (gathered name l)
					(cons name (cons 'many (map (lambda (b) (cdr (find-name name b))) l))))
				(define (fill t b dots?)
					(cond
						((name? t)
							(let ((e (find-name t b)))
								(cond
									((not e) (alias t))
									((eq? (cadr e) 'many) (wrong c (str "a name without the ... of its pattern: " (spelled t))))
									(else (cddr e)))))
						((not (pair? t)) t)
						((and (dots? (car t)) (pair? (cdr t))) (fill (cadr t) b (lambda (x) #f)))
						(else
							(let loop ((n 0) (r (cdr t)))
								(if (and (pair? r) (dots? (car r))) (loop (+ n 1) (cdr r)) (append (spread (car t) n b dots?) (peel (fill r b dots?))))))))
				# the list of all T behind N ellipses
				(define (spread t n b dots?)
					(if (= n 0) (list (fill t b dots?))
						(let ((many (filter (lambda (e) (eq? (cadr e) 'many)) (filter (lambda (e) e) (map (lambda (x) (find-name x b)) (names-of t))))))
							(if (null? many) (wrong c "nothing to repeat before ... in a template"))
							(let loop ((many many))
								(cond
									((all (lambda (e) (null? (cddr e))) many) '())
									((any (lambda (e) (null? (cddr e))) many) (wrong c "names of different lengths before 1 ..."))
									(else
										(append
											(spread t (- n 1) (append (map (lambda (e) (cons (car e) (caddr e))) many) b) dots?)
											(loop (map (lambda (e) (cons (car e) (cons 'many (cdr (cddr e))))) many)))))))))
				(define (names-of t) (cond ((pair? t) (append (names-of (car t)) (names-of (cdr t)))) ((name? t) (list t)) (else '())))
				(let loop ((l (cdr (cdr rules))))
					(if (null? l) (wrong c (str "no rule of " (spelled (peel (car x))) " takes this"))
						# the name of the macro itself is not looked at
						(let ((b (match (cdr (car (car l))) (cdr x) '()))) (if b (fill (cdr (car l)) b dots?) (loop (cdr l))))))))))
