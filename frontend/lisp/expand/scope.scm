# Names and what they mean. A name is a symbol, or an alias that a macro put in: it means what it is bound to itself, or else what its
# own name means in the scopes that are around the macro.
#
# A context is `(PLACE COUNT SCOPE ...)`: where the text is, how many macros were used on the way to it, and the scopes, the innermost
# first, each a list of `(NAME . MEANING)`. Scopes are only added inside, so the number of those around a macro says which they are, and
# the count tells the aliases of 1 use from all others that can meet them
#
# A meaning is `(var OUT)`, OUT its name in the core text, which no scope around it has; `(late OUT)`, a var that may not be used
# yet; `(prim NAME)`; `(form NAME)`; `(macro LEVEL NAME RULES)`; `(free SYMBOL)`
(define-library (frontend lisp expand scope)
	(import (owl toplevel) (only (frontend lisp expand read) complain place-of peel))
	(export context wrong at used-macro level inside bind-name bind-names enter leave-late plain make-name name? same? find-name meaning same-meaning? word?
		spelled out-name)
	(begin
		(define (context place count scopes) (cons place (cons count scopes)))
		(define scopes-of cddr)
		(define (wrong c why) (complain (car c) why))
		# C at the place of X
		(define (at x c) (cons (place-of x (car c)) (cdr c)))
		(define (used-macro c) (context (car c) (+ (cadr c) 1) (scopes-of c)))
		(define (level c) (length (scopes-of c)))
		(define (inside scope c) (context (car c) (cadr c) (cons scope (scopes-of c))))
		(define (enter x meaning c) (context (car c) (cadr c) (cons (cons (cons x meaning) (car (scopes-of c))) (cdr (scopes-of c)))))
		# the variables of the innermost scope with the names OUTS are late
		(define (leave-late outs c)
			(context (car c) (cadr c)
				(cons
					(map (lambda (e) (if (and (eq? (cadr e) 'var) (memq (caddr e) outs)) (list (car e) 'late (caddr e)) e)) (car (scopes-of c)))
					(cdr (scopes-of c)))))

		(define-record-type alias (make-name name level count) alias? (name alias-name) (level alias-level) (count alias-count))
		(define (name? x) (let ((x (peel x))) (or (symbol? x) (alias? x))))
		(define (same? x y)
			(cond
				((symbol? x) (eq? x y))
				((symbol? y) #f)
				(else (and (= (alias-count x) (alias-count y)) (same? (alias-name x) (alias-name y))))))
		(define (find-name x l) (cond ((null? l) #f) ((same? x (car (car l))) (car l)) (else (find-name x (cdr l)))))
		(define (spelled x) (if (alias? x) (spelled (alias-name x)) x))
		# the datum that X writes
		(define (plain x)
			(let ((x (peel x)))
				(cond ((pair? x) (cons (plain (car x)) (plain (cdr x)))) ((alias? x) (spelled x)) (else x))))

		(define (beyond n l) (if (= n 0) l (beyond (- n 1) (cdr l))))
		(define (meaning-in x scopes)
			(let loop ((l scopes))
				(cond
					((pair? l) (let ((e (find-name x (car l)))) (if e (cdr e) (loop (cdr l)))))
					((alias? x) (meaning-in (alias-name x) (beyond (- (length scopes) (alias-level x)) scopes)))
					(else (list 'free x)))))
		(define (meaning x c) (meaning-in (peel x) (scopes-of c)))
		(define (same-meaning? a b)
			(and (eq? (car a) (car b))
				(if (eq? (car a) 'macro) (and (= (cadr a) (cadr b)) (same? (caddr a) (caddr b))) (eq? (cadr a) (cadr b)))))
		# is X the word W, which only counts where it is not bound
		(define (word? x w c) (and (name? x) (same-meaning? (meaning x c) (list 'free w))))

		(define (taken? out scopes)
			(and (pair? scopes)
				(or
					(let loop ((l (car scopes)))
						(and (pair? l) (or (and (memq (cadr (car l)) '(var late prim)) (eq? (caddr (car l)) out)) (loop (cdr l)))))
					(taken? out (cdr scopes)))))
		(define (fresh s c)
			(let loop ((out s) (n 1)) (if (taken? out (scopes-of c)) (loop (string->symbol (str s "~" n)) (+ n 1)) out)))
		(define (starts-hash? s) (let ((l (string->list (symbol->string s)))) (and (pair? l) (= (car l) 35))))
		# C with the name X in its innermost scope, for a variable
		(define (bind-name x c)
			(let ((d (at x c)) (x (peel x)))
				(cond
					((not (name? x)) (wrong d "not a name where one is bound"))
					((starts-hash? (spelled x)) (wrong d (str "a name with # cannot be bound: " (spelled x))))
					((find-name x (car (scopes-of c))) (wrong d (str "bound twice in 1 scope: " (spelled x))))
					(else (enter x (list 'var (fresh (spelled x) c)) c)))))
		# C with 1 more scope, of the names XS
		(define (bind-names xs c) (fold (lambda (c x) (bind-name x c)) (inside '() c) xs))
		(define (out-name x c) (cadr (meaning x c)))))
