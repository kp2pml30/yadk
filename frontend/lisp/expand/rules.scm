# `syntax-rules`: `(ELLIPSIS WORDS (PATTERN . TEMPLATE) ...)`. A name of a pattern is bound as `(NAME one . FORM)`; before an ellipsis as
# `(NAME many B ...)`, each B what stands behind the name for 1 of the forms
(define-library (frontend lisp expand rules)
	(import (owl toplevel) (only (frontend lisp expand read) peel) (frontend lisp expand scope))
	(export make-rules apply-rules)
	(begin
		# X without places, so that a template has that of its use
		(define (bare x) (let ((x (peel x))) (if (pair? x) (cons (bare (car x)) (bare (cdr x))) x)))
		(define (among? x xs) (any (lambda (y) (same? y x)) xs))
		# is X the ellipsis, which it is not where it is a word
		(define (is-dots? x ellipsis words)
			(and (name? x) (if (eq? ellipsis '...) (eq? (spelled x) '...) (same? x ellipsis)) (not (among? x words))))
		(define (blank? x) (and (name? x) (eq? (spelled x) '_)))
		# the names that the pattern P binds
		(define (names-in p ellipsis words)
			(let names ((p p))
				(cond
					((pair? p) (append (names (car p)) (names (cdr p))))
					((and (name? p) (not (among? p words)) (not (is-dots? p ellipsis words)) (not (blank? p))) (list p))
					(else '()))))
		# the pattern P, which has a name once, and in each list at most 1 ellipsis, behind something
		(define (checked p ellipsis words c)
			(define (dots? x) (is-dots? x ellipsis words))
			(define (look p)
				(if (pair? p)
					(let loop ((l p) (n 0))
						(cond
							((pair? l)
								(if (dots? (car l)) (if (= n 0) (loop (cdr l) 1) (wrong c "2 ellipses in 1 list of a pattern")) (begin (look (car l)) (loop (cdr l) n))))
							((dots? l) (wrong c "an ellipsis behind a dot in a pattern")))))
				(if (and (pair? p) (dots? (car p))) (wrong c "an ellipsis with nothing before it in a pattern")))
			(look p)
			(let loop ((l (names-in p ellipsis words)))
				(cond ((null? l) p) ((among? (car l) (cdr l)) (wrong c (str "twice in 1 pattern: " (spelled (car l))))) (else (loop (cdr l))))))

		# the rules that XS, all behind the word `syntax-rules`, write
		(define (make-rules xs c)
			(let* ((own (and (pair? xs) (name? (car xs)))) (r (if own (cdr xs) xs)) (words (if (pair? r) (bare (car r)) #f)) (ellipsis (if own (peel (car xs)) '...)))
				(if (not (and (list? words) (all name? words) (list? (cdr r)))) (wrong c "syntax-rules without its list of words"))
				(cons ellipsis
					(cons words
						(map
							(lambda (x)
								(let ((d (at x c)) (x (peel x)))
									(if (and (list? x) (= (length x) 2) (pair? (peel (car x))))
										# the name of the macro itself is not looked at
										(let ((p (bare (car x)))) (cons (cons (car p) (checked (cdr p) ellipsis words (at (car x) d))) (bare (cadr x))))
										(wrong d "not a pattern and a template in syntax-rules"))))
							(cdr r))))))

		(define (pairs x) (if (pair? x) (+ 1 (pairs (cdr x))) 0))
		# the form X, which uses the macro with the meaning M, as its rules say
		(define (apply-rules m x c)
			(let* ((within (cadr m)) (rules (cadddr m)) (ellipsis (car rules)) (words (cadr rules)) (count (+ (cadr c) 1)))
				(define (alias x) (make-name x within count))
				(define (word? x) (among? x words))
				(define (dots? x) (is-dots? x ellipsis words))
				(define (repeated? x) (and (pair? (cdr x)) (dots? (cadr x))))
				(define (names p) (names-in p ellipsis words))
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
