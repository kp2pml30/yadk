# What a pushed program is by ../push/dec.mm0, whose own equations are read and applied here, down to the tuples of the .mm0 files:
# `pr A B` is `(A . B)`, a number is one, and a map is a list of `(NAME . VALUE)`, or 0 where it is `mz`
(define-library (frontend lisp tests decode)
	(import (owl toplevel) (only (owl sexp) read-ll))
	(export caller decoder entries nat)
	(begin
		(define files
			'("logic/word/widths.mm0" "model/yair/bottom/machine.mm0" "frontend/lisp/source/values.mm0" "frontend/lisp/source/machine.mm0"
				"frontend/lisp/source/primitives.mm0" "frontend/lisp/dialect/machine.mm0" "backend/amd64-bootstrap/proof/sx/dec.mm0" "frontend/lisp/push/dec.mm0"))
		(define (split c l)
			(foldr (λ (x parts) (if (eq? x c) (cons '() parts) (cons (cons x (car parts)) (cdr parts)))) (list '()) l))
		(define (chars s) (string->list (symbol->string s)))
		(define (starts? s with) (let ((l (string->list with))) (equal? (take (chars s) (length l)) l)))
		(define (sexps l) (let ((r (read-ll (list->string l)))) (and r (force-ll r))))

		# -- The rules, `(HEAD PATTERNS RESULT)`. In a pattern a variable is a symbol, and `sx_C X ...` is `(C X ...)`
		(define (pattern p)
			(cond
				((pair? p) (cons (car (pattern (car p))) (map pattern (cdr p))))
				((starts? p "sx_") (list (string->symbol (list->string (drop (chars p) 3)))))
				(else p)))
		(define (applied l) (if (null? (cdr l)) (car l) l))
		# from `... -> H -> F P ... = E`
		(define (from-theorem l)
			(let ((m (memq '-> l)))
				(if m
					(from-theorem (cdr m))
					(let ((e (memq '= l)))
						(and e (list (car l) (map pattern (cdr (take l (- (length l) (length e))))) (applied (cdr e))))))))
		# the names of `(A B: class)`, or #f with a dummy in it
		(define (binder b)
			(and (pair? b) (not (starts? (car b) "."))
				(foldr (λ (x r) (if (eq? x ':) '() (cons x r))) '() b)))
		(define (from-def name l body)
			(let loop ((l l) (names '()))
				(if (eq? (car l) ':) (list name names (applied body))
					(let ((b (binder (car l)))) (and b (loop (cdr l) (append names b)))))))
		(define (rule head body)
			(let ((h (and head (or (memq 'def head) (memq 'theorem head)))) (l (sexps body)))
				(and h l (pair? l)
					(cond
						((eq? (car h) 'def) (from-def (cadr h) (cddr h) l))
						((or (starts? (cadr h) "lpd_") (starts? (cadr h) "sxd_nats")) (from-theorem l))
						(else #false)))))
		(define (token c r) (case c ((#\;) (cons #\space r)) ((#\:) (ilist #\space #\: #\space r)) (else (cons c r))))
		# the equations of a function, which are theorems, stand before its definition
		(define (rules-of text)
			(let* ((lines (split #\newline (string->list text)))
					(code (foldr (λ (l r) (if (equal? (take l 2) '(#\- #\-)) r (foldr token (cons #\space r) l))) '() lines)))
				(let loop ((l (split #\$ code)) (defs '()) (theorems '()))
					(if (or (null? l) (null? (cdr l))) (append theorems defs)
						(lets ((head (sexps (car l))) (r (rule head (cadr l))))
							(cond ((not r) (loop (cddr l) defs theorems)) ((memq 'def head) (loop (cddr l) (cons r defs) theorems))
								(else (loop (cddr l) defs (cons r theorems)))))))))

		# -- What the rules leave: numbers, pairs and maps
		(define (nat n) (if (pair? n) (+ (* 2 (nat (cadr n))) (if (eq? (car n) 'B1) 1 0)) 0))
		(define (entries m) (if (eq? m 0) '() m))
		(define (behind m) (map (λ (e) (cons (+ (car e) 1) (cdr e))) (entries m)))
		# a sequence of octets is `(seq OCTET ...)`
		(define (sequence l) (cons 'seq (let loop ((l l)) (if (pair? l) (cons (nat (cadr l)) (loop (caddr l))) '()))))
		(define basic
			(list->ff
				(list (cons 'sxd_bytes sequence) (cons 'Tb0 (λ (n) (* 2 n))) (cons 'Tb1 (λ (n) (+ (* 2 n) 1))) (cons 'pr cons) (cons 'natv nat)
					(cons 'sxd_cons (λ (v m) (cons (cons 0 v) (behind m)))) (cons 'sxd_from1 behind) (cons 'lt_add (λ (s x) (cons x (entries s)))))))
		# never `empty`, which is false
		(define constants (put empty 'mz 0))
		(define (bind-all ps xs env)
			(define (bind env b)
				(let ((p (car b)) (x (cdr b)))
					(cond
						((not env) env)
						((symbol? p) (put env p x))
						((symbol? x) (and (eq? x (car p)) (null? (cdr p)) env))
						(else (and (eq? (car x) (car p)) (bind-all (cdr p) (cdr x) env))))))
			(and (= (length ps) (length xs)) (fold bind env (zip cons ps xs))))

		# from the FILES of the system FS the function `(call F ARGUMENTS)` of what they define; MORE does as `basic`, before it
		(define (caller fs files more)
			(define rules
				(fold (λ (t r) (put t (car r) (append (get t (car r) '()) (list (cdr r))))) empty
					(foldr append '() (map (λ (f) (rules-of (or (read-file-string fs f) (error "cannot read" f)))) files))))
			(define (value t env)
				(if (pair? t)
					(call (car t) (map (λ (x) (value x env)) (cdr t)))
					(let ((x (get env t rules))) (if (eq? x rules) (call t '()) x))))
			(define (call f xs)
				(let ((g (or (get more f #false) (get basic f #false))))
					(if g
						(apply g xs)
						(let loop ((l (get rules f '())))
							(if (null? l) (error "no equation for" (cons f xs))
								(let ((env (bind-all (caar l) xs constants)))
									(if env (value (cadar l) env) (loop (cdr l)))))))))
			call)
		# a function from the blocks of SX to the program of the dialect, `(NUMBER TYPES . BODY)` of each
		(define (decoder fs)
			(let ((call (caller fs files empty)))
				(λ (blocks) (entries (call 'lpd_prog (list blocks))))))))
